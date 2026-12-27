(** * States of place types

  The [Σ]-independent part of the place types of [typing/ltype.v]: place
  refinements and blocking patterns. The state of the pinned body of a unique
  borrow (see [uniq_util.v]) is a pair of a blocking pattern and a place
  refinement, held in a (Leibniz) ghost variable; this is why these are defined
  before the types. *)

From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Export syn_type prophecy.
From lrust.lang Require Import heap.
From lrust.util Require Import basic fancy_lists.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅 ℭ: syn_type.

(** * Utilities for sums

  Sum places ([SumLty] in [typing/ltype.v]) are refined by a sum of refinements
  ([prfn_struct] of [enumₛ]), whose payload is accessed with [psum_proj]; the folded
  type of a sum place replaces the type of its variant ([hlist_set]). *)

Section psum_proj.
  Context {A: Type} {F: A → Type}.

  (** The payload of a sum, if it is of variant [i]. *)
  Fixpoint psum_proj {Xl: list A} : ∀ i, psum F Xl → option (F (Xl !!ₗ i)) :=
    match Xl with
    | [] => fin_0_inv _
    | X :: Xl' => fin_S_inv (λ i, psum F (X :: Xl') → option (F ((X :: Xl') !!ₗ i)))
        (λ s, match s with inl a => Some a | inr _ => None end)
        (λ j s, match s with inl _ => None | inr s' => psum_proj j s' end)
    end.

  Lemma psum_proj_pinj {Xl: list A} i (x: F (Xl !!ₗ i)) : psum_proj i (pinj i x) = Some x.
  Proof.
    move: Xl i x. elim; [move=> i; by inv_fin i|]=> X Xl IH i.
    inv_fin i; [done|]=> j x /=. apply IH.
  Qed.

  Lemma psum_proj_Some {Xl: list A} i (s: psum F Xl) y : psum_proj i s = Some y → s = pinj i y.
  Proof.
    move: Xl i s y. elim; [move=> i; by inv_fin i|]=> X Xl IH i.
    inv_fin i; [by move=> [a|s'] y //= [=->]|]=> j [a|s'] y //= ?. f_equal. by apply IH.
  Qed.

  Definition psum_proj_or {Xl: list A} i (s: psum F Xl) (w: F (Xl !!ₗ i)) : F (Xl !!ₗ i) :=
    match psum_proj i s with Some y => y | None => w end.

  Lemma psum_proj_or_pinj {Xl: list A} i (x w: F (Xl !!ₗ i)) : psum_proj_or i (pinj i x) w = x.
  Proof. by rewrite /psum_proj_or psum_proj_pinj. Qed.
End psum_proj.
Global Arguments psum_proj_or : simpl never.

(** A property of the payload of a sum. *)
Fixpoint psum_all {A} {F: A → Type} (P: ∀ X, F X → Prop) {Xl} : psum F Xl → Prop :=
  match Xl with
  | [] => λ _, True
  | _ :: _ => λ s, match s with inl a => P _ a | inr s' => psum_all P s' end
  end.

Lemma psum_all_pinj_eq {A} {F: A → Type} (P: ∀ X, F X → Prop) {Xl: list A} i (x: F (Xl !!ₗ i)) :
  psum_all P (pinj i x) = P _ x.
Proof.
  move: Xl i x. elim; [move=> i; by inv_fin i|]=> X Xl IH i.
  inv_fin i; [done|]=> j x /=. apply IH.
Qed.

Section hlist_set.
  Context {A: Type} {F: A → Type}.

  (** Replacing the element at [i]. *)
  Fixpoint hlist_set {Xl} (xl: hlist F Xl) : ∀ i, F (Xl !!ₗ i) → hlist F Xl :=
    match xl in hlist _ Xl return ∀ i, F (Xl !!ₗ i) → hlist F Xl with
    | +[] => fin_0_inv _
    | @hcons _ _ X Xl' x xl' => fin_S_inv (λ i, F ((X :: Xl') !!ₗ i) → hlist F (X :: Xl'))
        (λ y, y +:: xl') (λ j y, x +:: hlist_set xl' j y)
    end.

  Lemma hlookup_hlist_set {Xl} (xl: hlist F Xl) i y : hlist_set xl i y +!! i = y.
  Proof. induction xl; inv_fin i; [done|]=> j y /=. apply IHxl. Qed.

  Lemma hlist_set_hlookup {Xl} (xl: hlist F Xl) i : hlist_set xl i (xl +!! i) = xl.
  Proof. induction xl; inv_fin i; [done|]=> j /=. by rewrite IHxl. Qed.

End hlist_set.

(** * Lookups in heterogeneous lists, and sums by their variant *)

Section hlist_lookup.
  Context {A: Type} {F G: A → Type}.

  Lemma hmap_hlookup (f: ∀ X, F X → G X) {Xl} (xl: hlist F Xl) i :
    hmap f xl +!! i = f _ (xl +!! i).
  Proof. induction xl; inv_fin i; [done|]=> j /=. apply IHxl. Qed.

  Lemma hcmap_lookup {Y} (f: ∀ X, F X → Y) {Xl} (xl: hlist F Xl) i :
    hcmap f xl !! fin_to_nat i = Some (f _ (xl +!! i)).
  Proof. induction xl; inv_fin i; [done|]=> j /=. apply IHxl. Qed.

  Lemma HForall_hlookup (Φ: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) i :
    HForall Φ xl → Φ _ (xl +!! i).
  Proof. move=> All. induction All; inv_fin i; [done|]=> j. apply IHAll. Qed.

  Lemma HForall_hlookup_iff (Φ: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) :
    HForall Φ xl ↔ ∀ i, Φ _ (xl +!! i).
  Proof.
    split; [intros H i; by apply HForall_hlookup|].
    induction xl as [|X Xl x xl IH]; intros H; constructor.
    - apply (H 0%fin).
    - apply IH=> i. apply (H (FS i)).
  Qed.

  (** A conjunction over the elements (as in the fixpoints over place types). *)
  Lemma foldr_and_hcmap (Φ: ∀ X, F X → Prop) {Xl} (xl: hlist F Xl) :
    foldr and True (hcmap Φ xl) ↔ HForall Φ xl.
  Proof.
    induction xl as [|X Xl x xl IH]; simpl; [split; [constructor|done]|].
    rewrite IH. split; [intros [??]; by constructor|by intros [??]%HForall_cons_inv].
  Qed.

  (** The maximum over the elements (as in the fixpoints over place types). *)
  Lemma foldr_max_hcmap_ge (f: ∀ X, F X → nat) {Xl} (xl: hlist F Xl) i :
    f _ (xl +!! i) ≤ foldr max 0 (hcmap f xl).
  Proof.
    induction xl; inv_fin i=>/=. { rewrite /llookup /=. lia. }
    move=> i. etrans; [by apply IHxl|lia].
  Qed.

  Lemma foldr_max_hcmap_lub (f: ∀ X, F X → nat) {Xl} (xl: hlist F Xl) n :
    (∀ i, f _ (xl +!! i) ≤ n) → foldr max 0 (hcmap f xl) ≤ n.
  Proof.
    induction xl as [|X Xl x xl IH]; intros H; simpl; [lia|].
    apply Nat.max_lub; [apply (H 0%fin)|apply IH=> i; apply (H (FS i))].
  Qed.

  Lemma psum_pinj_surj {Xl} (s: psum F Xl) : ∃ i x, s = pinj i x.
  Proof.
    destruct (to_xsum s) as [i x] eqn:E. exists i, x.
    by rewrite -(semi_iso' to_xsum of_xsum s) E.
  Qed.
End hlist_lookup.

(** * Place refinements

  A blocked place has no current value of type [~~𝔄] (e.g. [~~Zₛ = Z] cannot
  mention a prophecy). As in RefinedRust, refinements are therefore _place
  refinements_: [PlaceIn x] (a current value) or [PlaceProph x₀ f fb], denoting the
  prophecy [f] ([x₀] only witnesses inhabitation). Typically, [f] is the final
  value of the prophecy variable of a reborrow ([PlaceGhost]); [fb] is then the
  prophecy of its final fancy bytes ([design_docs/byte-prophecies.md]): its
  dependencies are part of the reservation of the refinement ([place_rfn_rsv]), so that
  the byte state of a blocked leaf depends only on reserved variables. *)

Inductive place_rfn (𝔄: syn_type) : Type :=
| PlaceIn (x: ~~𝔄)
| PlaceProph (x₀: ~~𝔄) (f: proph 𝔄) (fb: proph (list fbyte)).
Global Arguments PlaceIn {_} _.
Global Arguments PlaceProph {_} _ _ _.

(** The size of a value: the static size of its type, or (for an unsized type) the size of
    its value-dependent MiniRust type (for a slice, the size of its elements). *)
Definition syn_vbsize {𝔄} : ~~𝔄 → nat :=
  match 𝔄 return ~~𝔄 → nat with
  | sliceₛ 𝔅 => λ xs: list (~~𝔅), (length xs * syn_bsize 𝔅)%nat
  | gstructₛ L u 𝔄l => λ x,
      if u then mty_size (@syn_vmty (gstructₛ L u 𝔄l) x) else syn_bsize (gstructₛ L u 𝔄l)
  | pcellₛ lm => λ x, mty_size (@syn_vmty (pcellₛ lm) x)
  | uninit_lmₛ lm => λ x, mty_size (@syn_vmty (uninit_lmₛ lm) x)
  | dynₛ 𝔐 => λ x, mty_size (@syn_vmty (dynₛ 𝔐) x)
  | 𝔄' => λ _, syn_bsize 𝔄'
  end.

Lemma syn_vbsize_sized {𝔄} (x: ~~𝔄) : syn_sized 𝔄 → syn_vbsize x = syn_bsize 𝔄.
Proof.
  destruct 𝔄; try done;
    first [intros []%syn_sized_slice|destruct b; [|done]
      |intros Hs; rewrite /syn_vbsize /syn_bsize syn_vmty_sized //].
  intros Hs. rewrite /syn_vbsize /syn_bsize syn_vmty_sized //.
Qed.

(** The size of a value only depends on its metadata. *)
Lemma syn_vbsize_pmeta {𝔄} (x x': ~~𝔄) : syn_pmeta x = syn_pmeta x' → syn_vbsize x = syn_vbsize x'.
Proof.
  intros H. rewrite /syn_vbsize. destruct 𝔄; try done; rewrite /syn_vmty ?H //.
  simpl in H. injection H as H. f_equal. exact H.
Qed.

(** [fbs] truncated, or padded with [Uninit], to the length [n]. *)
Definition fit (n: nat) (fbs: list fbyte) : list fbyte :=
  take n fbs ++ replicate (n - length fbs) (inr Uninit).

Lemma length_fit n fbs : length (fit n fbs) = n.
Proof. rewrite /fit length_app length_take length_replicate. lia. Qed.

Lemma fit_length n fbs : length fbs = n → fit n fbs = fbs.
Proof. intros <-. by rewrite /fit take_ge // Nat.sub_diag app_nil_r. Qed.

(** The bytes [fbs] of a value of type [𝔄], normalized to the size of a sized type ([fit]). *)
Definition bfit (𝔄: syn_type) (fbs: list fbyte) : list fbyte :=
  if syn_sized 𝔄 then fit (syn_bsize 𝔄) fbs else fbs.

(** The final fancy bytes of (the prophecy variable of) a unique borrow
    ([design_docs/byte-prophecies.md]), normalized to the size of the value [x₀] of the time of
    the borrow ([fit], [syn_vbsize]; the size of a sized type, the size at the length of
    [x₀] for a slice, whose length does not change): the byte state of a blocked leaf has a
    pure length ([uniq_blocked_owned_b]), so that the byte state of a region can be sliced at the
    offsets of its nodes ([prfn_bpins_t]) and the bytes of a region overlaid with it
    ([prfn_breg]). The final bytes have that length anyway ([pbrel_length]), see
    [fit_length]. *)
Definition PlaceGhostB {𝔄} (x₀: ~~𝔄) (ζi: positive) : proph (list fbyte) :=
  λ π, fit (syn_vbsize x₀) (π (uniq_prvar x₀ ζi)).2.1.

(** The final bytes of a reborrow of a sized type, normalized ([bfit]). *)
Lemma fit_place_ghostb {𝔄} (x₀: ~~𝔄) ζi n π :
  syn_sized 𝔄 → n = syn_bsize 𝔄 →
  fit n (PlaceGhostB x₀ ζi π) = bfit 𝔄 ((π (uniq_prvar x₀ ζi)).2.1).
Proof.
  intros Hs ->. rewrite /PlaceGhostB (syn_vbsize_sized x₀ Hs) fit_length; [|apply length_fit].
  rewrite /bfit. by destruct (syn_sized 𝔄).
Qed.

Lemma length_place_ghostb_v {𝔄} (x₀: ~~𝔄) ζi π : length (PlaceGhostB x₀ ζi π) = syn_vbsize x₀.
Proof. apply length_fit. Qed.

Lemma length_place_ghostb {𝔄} (x₀: ~~𝔄) ζi π :
  syn_sized 𝔄 → length (PlaceGhostB x₀ ζi π) = syn_bsize 𝔄.
Proof. intros Hs. by rewrite length_place_ghostb_v syn_vbsize_sized. Qed.

(** The final value (and fancy bytes) of (the prophecy variable of) a unique borrow. *)
Definition PlaceGhost {𝔄} (x₀: ~~𝔄) (ζi: positive) : place_rfn 𝔄 :=
  PlaceProph x₀ (λ π, (π (uniq_prvar x₀ ζi)).1) (PlaceGhostB x₀ ζi).

(** Structured refinements of compound places. *)
Fixpoint prfn_struct (𝔄: syn_type) : Type :=
  match 𝔄 with
  | uniq_borₛ 𝔅 => thin_ptr * (place_rfn 𝔅 + prfn_struct 𝔅) * positive
  (* A box: the location and the fancy bytes of the pointee when the box was unfolded (they are
     not updated by the writes below the box, [design_docs/box-bytes.md], §4.1), and the
     refinement of the pointee. *)
  | boxₛ 𝔅 => thin_ptr * list fbyte * (place_rfn 𝔅 + prfn_struct 𝔅)
  (* A sum at a fixed variant: the refinement of the payload. *)
  | enumₛ _ 𝔅l => psum (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l
  (* An unfolded union ([design_docs/union-places.md], §2.2): its chunks, and one optional
     refinement per field ([None] for an invalid field). *)
  | unionₛ _ 𝔅l => list (list fbyte) * plist (λ 𝔅, option (place_rfn 𝔅 + prfn_struct 𝔅)) 𝔅l
  (* A struct: the refinements of the fields. *)
  | gstructₛ _ _ 𝔅l => plist (λ 𝔅, place_rfn 𝔅 + prfn_struct 𝔅) 𝔅l
  (* A slice: the refinements of its elements (their number is the length of the slice). *)
  | sliceₛ 𝔅 => list (place_rfn 𝔅 + prfn_struct 𝔅)
  | _ => Empty_set
  end%type.

(** A refinement is either a place refinement (for a leaf, or a folded compound
    place) or a structured refinement (for an unfolded compound place). *)
Definition prfn (𝔄: syn_type) : Type := (place_rfn 𝔄 + prfn_struct 𝔄)%type.

Definition place_rfn_wit {𝔄} (r: place_rfn 𝔄) : ~~𝔄 :=
  match r with PlaceIn x => x | PlaceProph x₀ _ _ => x₀ end.

Definition place_rfn_den {𝔄} (r: place_rfn 𝔄) : proph 𝔄 :=
  match r with
  | PlaceIn x => vπ x
  | PlaceProph _ f _ => f
  end.

Definition idx_dummy : Idx := (1%positive, ∅).

(** A witness value (only used for inhabitation of prophecy variables). *)
Fixpoint prfn_wit {𝔄} : prfn 𝔄 → ~~𝔄 :=
  match 𝔄 return prfn 𝔄 → ~~𝔄 with
  | uniq_borₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr (l', r', ξi) => (l', prfn_wit r', ξi, 0%nat, 0%nat, idx_dummy)
      end
  | boxₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr (l', bs, r') => ((l', bs), prfn_wit r')
      end
  | enumₛ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr s => psum_map1 (λ _ r', prfn_wit r') s
      end
  | unionₛ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr s => (s.1, pmap (λ _ o, match o with Some r' => Some (prfn_wit r') | None => None end) s.2)
      end
  | gstructₛ _ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr rs => pmap (λ _ r', prfn_wit r') rs
      end
  | sliceₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_wit lr
      | inr es => (λ r', prfn_wit r') <$> es
      end
  | _ => λ r, match r with inl lr => place_rfn_wit lr | inr e => match e with end end
  end.

(** The pointer metadata of a refinement: that of its witness (for a slice, its length: the
    number of the refinements of its elements, or the length of the value of a leaf; [PMThin]
    for a sized type). *)
Definition prfn_pmeta {𝔄} (r: prfn 𝔄) : ptr_meta := syn_pmeta (prfn_wit r).

(** * Layouts of the nodes of a region

  The offsets of the payloads of an enum and of the fields of a struct ([typing/bytes_layout.v]
  has their laws). *)
Definition enum_ly (EL: enum_layout) (𝔄l: syn_typel) : enum_layout :=
  enum_lay EL (syn_mty <$> 𝔄l) (syn_pbytes <$> 𝔄l).
(** The offsets of the payloads of an enum. *)
Definition enum_offsets (EL: enum_layout) (𝔄l: syn_typel) : list nat :=
  fst <$> (enum_ly EL 𝔄l).(el_vars).
Definition struct_offsets (L: struct_layout) (𝔄l: syn_typel) : list nat :=
  (struct_lay L (syn_mty <$> 𝔄l)).(sl_offsets).
(** The alignment of a tail [𝔗] of metadata [pm] (MiniRust's [compute_align] of the tail):
    the alignment of the value-dependent MiniRust type for a tail whose pointers carry a
    vtable (a trait object, or a struct with a trait-object tail), the static alignment
    otherwise. *)
Definition tail_align (𝔗: syn_type) (pm: ptr_meta) : nat :=
  if syn_kind 𝔗 is MKVtable then mty_align (lm_vmty (syn_meta 𝔗) pm) else syn_align 𝔗.

(** The offsets of the fields of [gstructₛ L u 𝔄l] for the metadata [pm] of the struct: for
    [u = false] those of [struct_offsets]; for [u = true] the head fields at the head layout
    [struct_hlay L] and the last field at the tail offset of its alignment [tail_align]
    (MiniRust's [Tuple] with an [unsized_field]). *)
Definition tstruct_goffsets (L: struct_layout) (𝔄l: syn_typel) (pm: ptr_meta) : list nat :=
  match last 𝔄l with
  | None => []
  | Some 𝔗 => let H := struct_hlay L (syn_mty <$> removelast 𝔄l) in
      H.(sl_offsets) ++ [hl_tail_offset H (tail_align 𝔗 pm)]
  end.
Definition struct_goffsets (L: struct_layout) (u: bool) (𝔄l: syn_typel) (pm: ptr_meta) : list nat :=
  if u then tstruct_goffsets L 𝔄l pm else struct_offsets L 𝔄l.
Global Arguments tstruct_goffsets : simpl never.

Section offset_folds.
  Context {A B: Type} {F: A → Type}.

  (** [f] at the position of a [psum], with the offset of that position. *)
  Fixpoint psum_at_offset (f: ∀ X, nat → F X → B) {Xl} (offsets: list nat) : psum F Xl → B :=
    match Xl with
    | [] => absurd
    | _ :: _ => λ s, match s with
        | inl a => f _ (default 0%nat (head offsets)) a
        | inr s' => psum_at_offset f (tail offsets) s'
        end
    end.
  Lemma psum_at_offset_pinj (f: ∀ X, nat → F X → B) {Xl: list A} offsets i x :
    psum_at_offset f offsets (@pinj _ F Xl i x) = f _ (nth (fin_to_nat i) offsets 0%nat) x.
  Proof.
    revert offsets. induction Xl as [|X Xl IH]; intros offsets; [inv_fin i|].
    revert x. inv_fin i; [by destruct offsets|]. intros j x. simpl.
    rewrite IH. destruct offsets; [|done].
    have Hn: ∀ n, nth n (@nil nat) 0%nat = 0%nat by intros [].
    change (tail (@nil nat)) with (@nil nat). by rewrite Hn.
  Qed.

  (** [f] at each [Some] position of a [plist] of options, with the offset of that position,
      folded from the last position to the first. *)
  Fixpoint popt_fold_offset (f: ∀ X, nat → F X → B → B) {Xl} (offsets: list nat) :
      plist (λ X, option (F X)) Xl → B → B :=
    match Xl with
    | [] => λ _ b, b
    | _ :: _ => λ '(o -:: xl') b,
        let b' := popt_fold_offset f (tail offsets) xl' b in
        match o with Some a => f _ (default 0%nat (head offsets)) a b' | None => b' end
    end.

  Lemma popt_fold_offset_pnone (f: ∀ X, nat → F X → B → B) Xl offsets b :
    popt_fold_offset f (Xl:=Xl) offsets (pnone Xl) b = b.
  Proof. revert offsets. induction Xl as [|X Xl IH]; intros offsets; [done|]. apply IH. Qed.

  Lemma popt_fold_offset_ponly (f: ∀ X, nat → F X → B → B) {Xl: list A} offsets i x b :
    popt_fold_offset f offsets (@ponly _ F Xl i (Some x)) b = f _ (nth (fin_to_nat i) offsets 0%nat) x b.
  Proof.
    revert offsets. induction Xl as [|X Xl IH]; intros offsets; [inv_fin i|].
    revert x. inv_fin i.
    - intros x. simpl. rewrite popt_fold_offset_pnone. by destruct offsets.
    - intros j x. simpl. rewrite IH. destruct offsets; [|done].
      have Hn: ∀ n, nth n (@nil nat) 0%nat = 0%nat by intros [].
      change (tail (@nil nat)) with (@nil nat). by rewrite Hn.
  Qed.

  (** An invariant of the accumulator. *)
  Lemma popt_fold_offset_ind (P: B → Prop) (f: ∀ X, nat → F X → B → B) {Xl} offsets
      (xl: plist (λ X, option (F X)) Xl) b :
    P b → (∀ X o a b', P b' → P (f X o a b')) → P (popt_fold_offset f offsets xl b).
  Proof.
    intros Hb Hf. revert offsets xl. induction Xl as [|X Xl IH]; intros offsets xl; [done|].
    destruct xl as [[a|] xl]; simpl; [apply Hf|]; apply IH.
  Qed.
End offset_folds.

(** * The bytes of the prophetic leaves of a region

  The bytes of a region (the pointee of a box, or the field of a union, up to the next pointer)
  at the positions of its prophetic leaves (blocked or reserved leaves, [PlaceProph]) are their
  byte prophecies; elsewhere they are the bytes recorded for the region (the bytes of the box,
  the chunks of the union, [prfn_den]). [prfn_bmask r n π]: for a region of [n] bytes of
  refinement [r], [Some b] at the positions of its prophetic leaves (whose bytes are fitted to
  their size, [fit]), [None] elsewhere. The children of a node are at the offsets of its layout
  at the metadata of its refinement (the tail of a struct with an unsized tail at the size of its value, [fslot]); a pointer ends
  the region. *)

(** The size of the slot of a field [r] of a struct ([u]: the struct has an unsized tail). *)
Definition fslot (u: bool) {X} (r: prfn X) : nat :=
  if u then mty_size (syn_vmty (prfn_wit r)) else syn_bsize X.

Definition place_rfn_bmask {𝔄} (lr: place_rfn 𝔄) (n: nat) : proph (list (option fbyte)) :=
  match lr with
  | PlaceIn _ => λ _, replicate n None
  | PlaceProph _ _ fb => λ π, Some <$> fit n (fb π)
  end.

(** The mask [mk] of a child, at offset [o] of the mask [acc] of its node. *)
Definition bmask_at (o: nat) (mk acc: list (option fbyte)) : list (option fbyte) :=
  list_inserts o mk acc.

(** The mask [mk] of a child at offset [o] merged into the mask [acc]: the [Some] entries of
    [mk] replace those of [acc] (the fields of a union may overlap). *)
Definition bmask_merge (o: nat) (mk acc: list (option fbyte)) : list (option fbyte) :=
  imap (λ j a, if decide (o ≤ j) then
    match mjoin (mk !! (j - o)%nat) with Some b => Some b | None => a end else a) acc.

Fixpoint prfn_bmask {𝔄} : prfn 𝔄 → nat → proph (list (option fbyte)) :=
  match 𝔄 return prfn 𝔄 → nat → proph (list (option fbyte)) with
  | enumₛ EL 𝔅l => λ r n π, match r with
      | inl lr => place_rfn_bmask lr n π
      | inr s => psum_at_offset (λ X o r',
          bmask_at o (prfn_bmask (𝔄:=X) r' (syn_bsize X) π) (replicate n None))
          (enum_offsets EL 𝔅l) s
      end
  (* The masks of the valid fields of a union may overlap: merged, [Some] wins
     ([bmask_merge]). *)
  | unionₛ UL 𝔅l => λ r n π, match r with
      | inl lr => place_rfn_bmask lr n π
      | inr s => popt_fold_offset (λ X o r' acc,
          bmask_merge o (prfn_bmask (𝔄:=X) r' (syn_bsize X) π) acc)
          (union_offsets UL 𝔅l) s.2 (replicate n None)
      end
  | gstructₛ L u 𝔅l => λ r n π, match r with
      | inl lr => place_rfn_bmask lr n π
      | inr rs => fill_fields (zip (struct_goffsets L u 𝔅l (prfn_pmeta r))
          (plist_to_list (pmap (G:=λ _, list (option fbyte))
            (λ X r', prfn_bmask (𝔄:=X) r' (fslot u r') π) rs))) (replicate n None)
      end
  | sliceₛ 𝔅 => λ r n π, match r with
      | inl lr => place_rfn_bmask lr n π
      | inr es => fill_fields (imap (λ j e, ((j * syn_bsize 𝔅)%nat, prfn_bmask e (syn_bsize 𝔅) π)) es)
          (replicate n None)
      end
  | _ => λ r n π, match r with inl lr => place_rfn_bmask lr n π | inr _ => replicate n None end
  end.

(** The bytes [bs] overlaid with the mask [mk]. *)
Definition bover (mk: list (option fbyte)) (bs: list fbyte) : list fbyte :=
  imap (λ j b, default b (mjoin (mk !! j))) bs.

(** The bytes of a region of refinement [r] whose recorded bytes are [bs]. *)
Definition prfn_breg {𝔄} (r: prfn 𝔄) (bs: list fbyte) : proph (list fbyte) :=
  λ π, bover (prfn_bmask r (length bs) π) bs.

(** The chunks [rc] of a union (of chunk ranges [chs]) overlaid with the mask [mk] of a field
    at offset [o]. *)
Definition uover (chs: list (nat * nat)) (rc: list (list fbyte)) (o: nat)
    (mk: list (option fbyte)) : list (list fbyte) :=
  imap (λ k c, match chs !! k with
    | Some ch => imap (λ j b,
        if decide (o ≤ ch.1 + j)%nat then default b (mjoin (mk !! (ch.1 + j - o)%nat)) else b) c
    | None => c
    end) rc.

(** The chunks of an unfolded union of chunks [rc] at the field refinements [rs]: overlaid
    with the masks of the valid fields. *)
Definition prfn_uchunks {UL 𝔅l} (rc: list (list fbyte))
    (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) : proph (list (list fbyte)) :=
  λ π, popt_fold_offset (λ X o r' acc, uover (union_chs UL 𝔅l) acc o (prfn_bmask (𝔄:=X) r' (syn_bsize X) π))
    (union_offsets UL 𝔅l) rs rc.

(** The denotation of a refinement. *)
Fixpoint prfn_den {𝔄} : prfn 𝔄 → proph 𝔄 :=
  match 𝔄 return prfn 𝔄 → proph 𝔄 with
  | uniq_borₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr (l', r', ξi) => λ π, (prfn_den r' π, (π (uniq_prvar (prfn_wit r') ξi)).1)
      end
  (* A box: the bytes of its pointee, the bytes recorded in the refinement overlaid with the
     byte prophecies of the prophetic leaves of the pointee ([prfn_breg]). *)
  | boxₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr (l', bs, r') => λ π, ((l', prfn_breg r' bs π), prfn_den r' π)
      end
  | enumₛ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr s => λ π, psum_map1 (λ _ r', prfn_den r' π) s
      end
  (* An unfolded union: its chunks overlaid with the byte prophecies of the prophetic leaves of
     its valid fields ([prfn_uchunks]), and the denotations of the valid fields. *)
  | unionₛ UL 𝔅l => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr s => λ π, (prfn_uchunks (UL:=UL) s.1 s.2 π,
          pmap (λ _ o, match o with Some r' => Some (prfn_den r' π) | None => None end) s.2)
      end
  | gstructₛ _ _ 𝔅l => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr rs => λ π, pmap (λ _ r', prfn_den r' π) rs
      end
  | sliceₛ 𝔅 => λ r, match r with
      | inl lr => place_rfn_den lr
      | inr es => λ π, (λ r', prfn_den r' π) <$> es
      end
  | _ => λ r, match r with inl lr => place_rfn_den lr | inr e => match e with end end
  end.


(** ** Laws of the masks of regions *)

Lemma psum_at_offset_ind {A B} {F: A → Type} (P: B → Prop) (f: ∀ X, nat → F X → B) {Xl} offsets
    (s: psum F Xl) :
  (∀ X o a, P (f X o a)) → P (psum_at_offset f offsets s).
Proof.
  intros Hf. revert offsets s. induction Xl as [|X Xl IH]; intros offsets s; [destruct s|].
  destruct s as [a|s]; [apply Hf|apply IH].
Qed.

Lemma length_bmask_at o mk acc : length (bmask_at o mk acc) = length acc.
Proof. apply length_inserts. Qed.

Lemma length_bmask_merge o mk acc : length (bmask_merge o mk acc) = length acc.
Proof. apply length_imap. Qed.

Lemma length_place_rfn_bmask {𝔄} (lr: place_rfn 𝔄) n π : length (place_rfn_bmask lr n π) = n.
Proof. destruct lr; by rewrite /= ?length_replicate ?length_fmap ?length_fit. Qed.

Lemma length_prfn_bmask {𝔄} (r: prfn 𝔄) n π : length (prfn_bmask r n π) = n.
Proof.
  destruct 𝔄; destruct r as [lr|rr]; try apply length_place_rfn_bmask; simpl;
    try apply length_replicate.
  - by rewrite length_fill_fields length_replicate.
  - apply (psum_at_offset_ind (λ acc, length acc = n)). intros. by rewrite length_bmask_at length_replicate.
  - by rewrite length_fill_fields length_replicate.
  - apply (popt_fold_offset_ind (λ acc, length acc = n)); [apply length_replicate|].
    intros ????. by rewrite length_bmask_merge.
Qed.

Lemma length_bover mk bs : length (bover mk bs) = length bs.
Proof. apply length_imap. Qed.

Lemma bover_none n bs : bover (replicate n None) bs = bs.
Proof.
  apply list_eq=> j. rewrite /bover list_lookup_imap.
  destruct (bs !! j) as [b|]; [|done]. simpl.
  destruct (decide (j < n)) as [?|?]; [by rewrite lookup_replicate_2|by rewrite (proj1 (lookup_replicate_None _ _ _)); [|lia]].
Qed.

Lemma prfn_breg_length {𝔄} (r: prfn 𝔄) bs π : length (prfn_breg r bs π) = length bs.
Proof. apply length_bover. Qed.

Lemma lookup_bover mk bs j :
  bover mk bs !! j = (λ b, default b (mjoin (mk !! j))) <$> bs !! j.
Proof. by rewrite /bover list_lookup_imap. Qed.

Lemma prfn_bmask_inl {𝔄} (lr: place_rfn 𝔄) n π :
  prfn_bmask (inl lr) n π = place_rfn_bmask lr n π.
Proof. by destruct 𝔄. Qed.

Lemma prfn_breg_in {𝔄} (x: ~~𝔄) bs π : prfn_breg (inl (PlaceIn x)) bs π = bs.
Proof. by rewrite /prfn_breg prfn_bmask_inl bover_none. Qed.

Lemma uover_none chs rc o n : uover chs rc o (replicate n None) = rc.
Proof.
  apply list_eq=> k. rewrite /uover list_lookup_imap.
  destruct (rc !! k) as [c|]; [|done]. simpl. f_equal.
  destruct (chs !! k) as [ch|]; [|done].
  apply list_eq=> j. rewrite list_lookup_imap. destruct (c !! j) as [b|]; [|done]. simpl.
  case_decide; [|done].
  destruct (decide (ch.1 + j - o < n)%nat) as [?|?];
    [by rewrite lookup_replicate_2|by rewrite (proj1 (lookup_replicate_None _ _ _)); [|lia]].
Qed.

Lemma prfn_den_inl {𝔄} (lr: place_rfn 𝔄) : prfn_den (inl lr) = place_rfn_den lr.
Proof. by destruct 𝔄. Qed.

Lemma prfn_den_in {𝔄} (x: ~~𝔄) : prfn_den (inl (PlaceIn x)) = vπ x.
Proof. by destruct 𝔄. Qed.

Lemma prfn_wit_inl {𝔄} (lr: place_rfn 𝔄) : prfn_wit (inl lr) = place_rfn_wit lr.
Proof. by destruct 𝔄. Qed.

Lemma prfn_wit_in {𝔄} (x: ~~𝔄) : prfn_wit (inl (PlaceIn x)) = x.
Proof. by destruct 𝔄. Qed.

Lemma prfn_pmeta_inl {𝔄} (lr: place_rfn 𝔄) : prfn_pmeta (inl lr) = syn_pmeta (place_rfn_wit lr).
Proof. by rewrite /prfn_pmeta prfn_wit_inl. Qed.

Lemma prfn_pmeta_slice {𝔄} (es: list (prfn 𝔄)) :
  prfn_pmeta (𝔄:=sliceₛ 𝔄) (inr es) = PMLen (length es).
Proof. by rewrite /prfn_pmeta /= length_fmap. Qed.

Lemma prfn_pmeta_sized {𝔄} (r: prfn 𝔄) : syn_sized 𝔄 → prfn_pmeta r = PMThin.
Proof. apply syn_pmeta_sized. Qed.

Lemma prfn_pmeta_eq_sized {𝔄} (r r': prfn 𝔄) : syn_sized 𝔄 → prfn_pmeta r' = prfn_pmeta r.
Proof. intros ?. by rewrite !prfn_pmeta_sized. Qed.

Lemma prfn_pmeta_syn_sized {𝔄} (r: prfn 𝔄) (x: ~~𝔄) : syn_sized 𝔄 → prfn_pmeta r = syn_pmeta x.
Proof. intros ?. by rewrite prfn_pmeta_sized // syn_pmeta_sized. Qed.

(** The metadata of a refinement is kept (the side condition of the accesses of a place
    rooted at a unique borrow, whose root value has the metadata of its referent). *)
(** The equations of the metadata of refinements of later files ([typing/lpath.v]). *)
Create HintDb solve_pmeta.

Ltac solve_pmeta :=
  first [done | by rewrite !prfn_pmeta_inl | by apply prfn_pmeta_eq_sized |
         by apply prfn_pmeta_syn_sized | solve [eauto with solve_pmeta]].

(** * Reservations

  [prfn_rsv r ζl]: the denotations of the prophetic leaves ([PlaceProph]) of [r]
  depend only on [ζl]; so do the final values of the nested unique borrows with a
  structured refinement (which are part of the denotation of [r]). A compound place behind a unique borrow holds a reservation
  of the borrow's prophecy variable for such a [ζl] (see [cpd_own] in
  [typing/ltype.v]), so that it can be resolved while some of its leaves are
  blocked. *)

Definition place_rfn_rsv {𝔄} (r: place_rfn 𝔄) (ζl: list proph_var) : Prop :=
  match r with PlaceIn _ => True | PlaceProph _ f fb => f ./ ζl ∧ fb ./ ζl end.

Fixpoint prfn_rsv {𝔄} : prfn 𝔄 → list proph_var → Prop :=
  match 𝔄 return prfn 𝔄 → list proph_var → Prop with
  | uniq_borₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr (_, r', ξi) => prfn_rsv r' ζl ∧
          (λ π, (π (uniq_prvar (prfn_wit r') ξi)).1) ./ ζl
      end
  | boxₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr (_, _, r') => prfn_rsv r' ζl
      end
  | enumₛ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr s => psum_all (λ _ r', prfn_rsv r' ζl) s
      end
  | unionₛ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr s =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, option (prfn 𝔅)) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs,
                 match phd rs with Some r' => prfn_rsv r' ζl | None => True end ∧ go 𝔅l' (ptl rs)
             end) 𝔅l s.2
      end
  | gstructₛ _ _ 𝔅l => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr rs =>
          (fix go (𝔅l: list syn_type) : plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop :=
             match 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop with
             | [] => λ _, True
             | 𝔅 :: 𝔅l' => λ rs, prfn_rsv (phd rs) ζl ∧ go 𝔅l' (ptl rs)
             end) 𝔅l rs
      end
  | sliceₛ 𝔅 => λ r ζl, match r with
      | inl lr => place_rfn_rsv lr ζl
      | inr es => Forall (λ r', prfn_rsv r' ζl) es
      end
  | _ => λ r ζl, match r with inl lr => place_rfn_rsv lr ζl | inr e => match e with end end
  end.

Lemma prfn_rsv_inl {𝔄} (lr: place_rfn 𝔄) ζl : prfn_rsv (inl lr) ζl = place_rfn_rsv lr ζl.
Proof. by destruct 𝔄. Qed.

Lemma prfn_rsv_in {𝔄} (x: ~~𝔄) ζl : prfn_rsv (inl (PlaceIn x)) ζl.
Proof. by rewrite prfn_rsv_inl. Qed.

Lemma proph_dep_weaken {A} (vπ: proph A) ζl ζl' :
  (∀ ζ, ζ ∈ ζl → ζ ∈ ζl') → vπ ./ ζl → vπ ./ ζl'.
Proof. move=> In Dep π π' Eqv. apply Dep=> ζ ?. by apply Eqv, In. Qed.

Lemma prfn_rsv_weaken {𝔄} (r: prfn 𝔄) ζl ζl' :
  (∀ ζ, ζ ∈ ζl → ζ ∈ ζl') → prfn_rsv r ζl → prfn_rsv r ζl'.
Proof.
  move=> In. have Hl: ∀ (𝔅: syn_type) (lr: place_rfn 𝔅),
    place_rfn_rsv lr ζl → place_rfn_rsv lr ζl'.
  { move=> ? [?|???] /=; [done|]. move=> [??]. split; by eapply proph_dep_weaken. }
  move: 𝔄 r. fix FIX 1. move=> 𝔄 r.
  destruct 𝔄; destruct r as [lr|r]; simpl; try apply Hl; try (destruct r; fail);
    try (match goal with |- Forall _ _ → Forall _ _ =>
      let Hf := fresh in intros Hf; induction Hf; constructor; [by apply FIX|done] end).
  - destruct r as [[l' r'] ξi]. move=> [??]. split; [by apply FIX|].
    by eapply proph_dep_weaken.
  - move: r. elim: l=> [|𝔅 𝔅l IH] rs /=; [done|].
    destruct rs as [r' rs']. move=> [??]. split; [by apply FIX|by apply IH].
  - move: r. elim: l=> [|𝔅 𝔅l IH] s /=; [by destruct s|].
    destruct s as [r'|s']; [by apply FIX|by apply IH].
  - destruct r as [rc r]. simpl. move: r. elim: l=> [|𝔅 𝔅l IH] rs /=; [done|].
    destruct rs as [[r'|] rs']; simpl; move=> [??]; split; [by apply FIX|by apply IH|done|by apply IH].
  - destruct r as [[l' bs] r']. apply FIX.
Qed.

(** The refinement of a sum at variant [i], with payload refinement [r]. *)
Definition prfn_sum {EL 𝔄l} (i: fin (length 𝔄l)) (r: prfn (𝔄l !!ₗ i)) : prfn (enumₛ EL 𝔄l) :=
  inr (pinj (F:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) i r).

Global Arguments prfn_sum : simpl never.

Lemma prfn_den_sum {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) :
  prfn_den (prfn_sum (EL:=EL) i r) = λ π, pinj i (prfn_den r π).
Proof. rewrite /prfn_sum /=. fun_ext=> π. by rewrite psum_map1_pinj. Qed.

Lemma pmap_opt_pnone {A} {F G: A → Type} (f: ∀ X, F X → G X) (Xl: list A) :
  pmap (λ X o, match o with Some a => Some (f X a) | None => None end) (pnone (F:=F) Xl) = pnone Xl.
Proof. induction Xl as [|X Xl IH]; [done|]. simpl. by rewrite IH. Qed.

Lemma pmap_opt_ponly {A} {F G: A → Type} (f: ∀ X, F X → G X) {Xl: list A} i (x: F (Xl !!ₗ i)) :
  pmap (λ X o, match o with Some a => Some (f X a) | None => None end) (ponly i (Some x)) =
    ponly i (Some (f _ x)).
Proof.
  induction Xl as [|X Xl IH]; [inv_fin i|]. revert x. inv_fin i; simpl.
  - intros x. by rewrite pmap_opt_pnone.
  - intros j x. by rewrite IH.
Qed.

(** The pattern of a [plist] of options: which entries are [Some]. *)
Fixpoint upat_p {A} {F: A → Type} {Xl: list A} : plist (λ X, option (F X)) Xl → list bool :=
  match Xl with [] => λ _, [] | _ :: _ => λ '(o -:: xl'), bool_decide (is_Some o) :: upat_p xl' end.

(** The refinements of the entries of an unfolded union whose valid fields are leaves. *)
Definition uin_entries {𝔄l} (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) : plist (λ 𝔅, option (prfn 𝔅)) 𝔄l :=
  pmap (λ _ o, match o with Some y => Some (inl (PlaceIn y)) | None => None end) xs.

(** The refinement of an unfolded union whose only valid field is [i], with chunks [rc] and
    field refinement [r]. *)
Definition prfn_union {UL 𝔄l} (i: fin (length 𝔄l)) (rc: list (list fbyte)) (r: prfn (𝔄l !!ₗ i))
    : prfn (unionₛ UL 𝔄l) :=
  inr (rc, ponly (F:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) i (Some r)).

Global Arguments prfn_union : simpl never.

Lemma prfn_den_union {UL 𝔄l} i rc (r: prfn (𝔄l !!ₗ i)) :
  prfn_den (prfn_union (UL:=UL) i rc r) = λ π,
    (uover (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i) (prfn_bmask r (syn_bsize (𝔄l !!ₗ i)) π),
     ponly i (Some (prfn_den r π))).
Proof.
  rewrite /prfn_union /=. fun_ext=> π. rewrite /prfn_uchunks popt_fold_offset_ponly.
  by rewrite (pmap_opt_ponly (λ _ r', prfn_den r' π)).
Qed.

(** The refinement of an unfolded struct whose fields are the values [xs]. *)
Definition prfn_fields_in {𝔄l} (L: struct_layout) (xs: plist (~~) 𝔄l) : prfn (structₛ L 𝔄l) :=
  inr (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs).

Lemma prfn_den_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) :
  prfn_den (prfn_fields_in L xs) = vπ (𝔄:=structₛ L 𝔄l) xs.
Proof.
  fun_ext=> π. rewrite /prfn_fields_in /=. induction 𝔄l as [|𝔄 𝔄l IH]; [done|].
  destruct xs as [x xs]. by rewrite /= prfn_den_in IH.
Qed.

Lemma prfn_rsv_struct {𝔄l} L u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) ζl :
  prfn_rsv (𝔄:=gstructₛ L u 𝔄l) (inr rs) ζl ↔ pforall (λ _ r, prfn_rsv r ζl) rs.
Proof.
  induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. destruct rs as [r rs]. simpl.
  split; intros [? Hr]; split; try done; by apply IH.
Qed.

Lemma prfn_rsv_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) ζl : prfn_rsv (prfn_fields_in L xs) ζl.
Proof.
  rewrite /prfn_fields_in /=. induction 𝔄l as [|𝔄 𝔄l IH]; [done|].
  destruct xs as [x xs]. split; [apply prfn_rsv_in|apply IH].
Qed.

Lemma prfn_rsv_sum {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) ζl :
  prfn_rsv (prfn_sum (EL:=EL) i r) ζl = prfn_rsv r ζl.
Proof. rewrite /prfn_sum /=. apply (psum_all_pinj_eq (λ _ r', prfn_rsv r' ζl)). Qed.

(** As [prfn_rsv_sum], [prfn_den_sum], after [simpl]. *)
Lemma prfn_rsv_sum' {EL 𝔄l} i (r: prfn (𝔄l !!ₗ i)) ζl :
  match prfn_sum (EL:=EL) i r with
  | inl lr => place_rfn_rsv lr ζl
  | inr s => psum_all (λ _ r', prfn_rsv r' ζl) s
  end = prfn_rsv r ζl.
Proof. exact (prfn_rsv_sum (EL:=EL) i r ζl). Qed.

(** The denotation of [PlaceGhost x₀ ζi] depends only on the prophecy variable. *)
Lemma place_ghost_dep {𝔄} (x₀: ~~𝔄) ζi :
  place_rfn_den (PlaceGhost x₀ ζi) ./ [uniq_prvar x₀ ζi].
Proof. apply (proph_dep_constr fst (λ π, π (uniq_prvar x₀ ζi))), proph_dep_one. Qed.

(** So does its byte prophecy. *)
Lemma place_ghostb_dep {𝔄} (x₀: ~~𝔄) ζi : PlaceGhostB x₀ ζi ./ [uniq_prvar x₀ ζi].
Proof.
  apply (proph_dep_constr (λ c, fit (syn_vbsize x₀) c.2.1) (λ π, π (uniq_prvar x₀ ζi))),
    proph_dep_one.
Qed.

Lemma place_ghost_rsv {𝔄} (x₀: ~~𝔄) ζi : place_rfn_rsv (PlaceGhost x₀ ζi) [uniq_prvar x₀ ζi].
Proof. split; [apply place_ghost_dep|apply place_ghostb_dep]. Qed.

(** The byte dependency of a byte state [bπ] of a refinement: [bπ] depends only on the
    variables of any reservation of the refinement ([design_docs/byte-prophecies.md]). A
    blocked leaf stores it for its place refinement ([place_rfn_bdep]), the body of a
    compound place in [Uniq] mode for its refinement ([prfn_bdep]); for a constant byte state
    it holds trivially. *)
Definition place_rfn_bdep {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) : Prop :=
  ∀ ζl, place_rfn_rsv lr ζl → bπ ./ ζl.
Definition prfn_bdep {𝔄 B} (r: prfn 𝔄) (bπ: proph B) : Prop :=
  ∀ ζl, prfn_rsv r ζl → bπ ./ ζl.

(** The pin of the byte state [bπ] of a blocked leaf at its place refinement
    ([design_docs/union-cells-and-byte-prophecies.md], §13.4): a prophetic refinement (the
    final value of a reborrow) gives the byte state, [fb] (the final bytes of the reborrow,
    [PlaceGhostB]). *)
Definition place_rfn_bpin {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) : Prop :=
  match lr with PlaceProph _ _ fb => ∀ π, bπ π = fb π | PlaceIn _ => True end.

Lemma place_ghost_bpin {𝔄} (x₀: ~~𝔄) ζi : place_rfn_bpin (PlaceGhost x₀ ζi) (PlaceGhostB x₀ ζi).
Proof. done. Qed.

Lemma proph_dep_const_fun {A} (vπ: proph A) a ζl : (∀ π, vπ π = a) → vπ ./ ζl.
Proof. move=> Hc π π' _. by rewrite !Hc. Qed.

Lemma prfn_bdep_const {𝔄 B} (r: prfn 𝔄) (bπ: proph B) fbs : (∀ π, bπ π = fbs) → prfn_bdep r bπ.
Proof. move=> ???. by eapply proph_dep_const_fun. Qed.

Lemma prfn_bdep_inl {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) :
  prfn_bdep (inl lr) bπ ↔ place_rfn_bdep lr bπ.
Proof. by rewrite /prfn_bdep /place_rfn_bdep; setoid_rewrite prfn_rsv_inl. Qed.

Lemma place_ghost_bdep {𝔄} (x₀: ~~𝔄) ζi :
  place_rfn_bdep (PlaceGhost x₀ ζi) (PlaceGhostB x₀ ζi).
Proof. by move=> ? [_ ?]. Qed.

(** The mask depends only on the variables of a reservation of the refinement. *)
Lemma prfn_bmask_dep {𝔄} (r: prfn 𝔄) n ζl : prfn_rsv r ζl → (λ π, prfn_bmask r n π) ./ ζl.
Proof.
  move: 𝔄 r n. fix FIX 1. intros 𝔄 r n Hr π π' Hπ.
  have Hl : ∀ X (lr: place_rfn X) n, place_rfn_rsv lr ζl →
      place_rfn_bmask lr n π = place_rfn_bmask lr n π'.
  { intros X [?|???] n' Hlr; [done|]. destruct Hlr as [_ Hfb]. by rewrite /= (Hfb π π' Hπ). }
  destruct 𝔄; destruct r as [lr|rr]; try (apply Hl; by rewrite -prfn_rsv_inl); simpl; try done.
  - (* gstruct *) f_equal. f_equal. f_equal. rewrite prfn_rsv_struct in Hr.
    induction l as [|X Xl IH]; [done|]. destruct rr as [r rs], Hr as [Hr Hrs]. simpl.
    f_equal; [by apply (FIX _ r _ Hr)|by apply IH].
  - (* enum *) generalize (enum_offsets e l). induction l as [|X Xl IH]; [by destruct rr|].
    intros offsets. destruct rr as [r|rs]; simpl in Hr |- *.
    + by rewrite (FIX _ r _ Hr π π' Hπ).
    + by apply IH.
  - (* slice *) f_equal. apply imap_ext=> j e Hj. f_equal. apply (FIX _ e _); [|done].
    by apply (Forall_lookup_1 _ _ _ _ Hr Hj).
  - (* union *) destruct rr as [rc s]. simpl in Hr |- *. generalize (union_offsets u l).
    generalize (replicate n (@None fbyte)). induction l as [|X Xl IH]; [done|].
    intros acc offsets. destruct s as [[r|] s], Hr as [Hr Hrs]; simpl.
    + by rewrite (FIX _ r _ Hr π π' Hπ) (IH s Hrs).
    + by apply IH.
Qed.

(** * Blocking patterns *)

(** The [Σ]-independent part of a place type: which subplaces are blocked,
    and at which lifetime. *)
Inductive lpat :=
| PatLeaf
| PatUniqBlocked (α: lft)
| PatUniq (p: lpat)
| PatOwn (p: lpat)
(* A struct, with the patterns of its fields, see [GStructLty] in [typing/ltype.v]. The array
   and slice nodes use it too. *)
| PatStruct (ps: list lpat)
(* A shared-blocked place: shared at [α] (its value does not change), with the pattern [p]
   of its contents, see [ShrBlocked] in [typing/ltype.v]. *)
| PatShrBlocked (α: lft) (p: lpat)
(* A sum at a fixed variant, see [SumLty] in [typing/ltype.v]. *)
| PatSum (p: lpat)
(* An opened subplace ([OpenedLty] in [typing/ltype.v],
   [design_docs/opened-lty-nested-plan.md]): the open tokens of the keys [κl] (of
   [typing/lft_count.v]) keep [κo] alive; [p] is the pattern of the contents. *)
| PatOpened (κo: lft) (κl: list (lft * list lft)) (p: lpat).

Global Instance lpat_inhabited : Inhabited lpat := populate PatLeaf.

Definition pat_uniq (p: lpat) : lpat := match p with PatUniq p' => p' | _ => PatLeaf end.
Definition pat_own (p: lpat) : lpat := match p with PatOwn p' => p' | _ => PatLeaf end.
Definition pat_sum (p: lpat) : lpat := match p with PatSum p' => p' | _ => PatLeaf end.
Definition pat_opened (p: lpat) : lpat := match p with PatOpened _ _ p' => p' | _ => PatLeaf end.
Definition pat_shr (p: lpat) : lpat := match p with PatShrBlocked _ p' => p' | _ => PatLeaf end.
(** The patterns of the fields of a struct (missing ones are [PatLeaf]). *)
Definition pat_struct (p: lpat) : list lpat :=
  match p with PatStruct ps => ps | _ => [] end.

(** The blocked lifetimes of a pattern. Blocked places behind a nested unique
    borrow are included: this is the _nested membership condition_ (the pinned body
    of a borrow only admits states whose blocked lifetimes, also behind nested
    unique borrows, are included in its pattern lifetime, so that a nested borrow
    can be folded back once the outer one has ended; see [ltype_uniq_unblock_fold]
    in [typing/ltype.v]). *)
Fixpoint pat_blk_lfts (p: lpat) : list lft :=
  match p with
  | PatLeaf => []
  | PatUniq p' => pat_blk_lfts p'
  | PatUniqBlocked α => [α]
  | PatOwn p' => pat_blk_lfts p'
  | PatStruct ps =>
      (fix go ps := match ps with [] => [] | p :: ps => pat_blk_lfts p ++ go ps end) ps
  | PatSum p' => pat_blk_lfts p'
  | PatShrBlocked α p' => α :: pat_blk_lfts p'
  (* The lifetime kept alive by the tokens, and the blocked lifetimes of the contents. *)
  | PatOpened κo _ p' => κo :: pat_blk_lfts p'
  end.

Lemma pat_blk_lfts_struct ps :
  pat_blk_lfts (PatStruct ps) = concat (pat_blk_lfts <$> ps).
Proof.
  cbn [pat_blk_lfts]. induction ps as [|p ps IH]; [done|]. simpl. f_equal. exact IH.
Qed.

(** The pattern of a leaf at a state: a structured refinement (of an unfolded
    compound place) is seen by a leaf as blocked at [κ]; an opened whole referent (at an
    unstructured refinement, [OpenedLty] in [Uniq] mode) as blocked at the lifetime [κo]
    kept alive by its tokens (the leaf view is vacuous at [[†κo]]); a shared-blocked whole
    referent (at an unstructured refinement, [ShrBlocked (OfTy _) α] in [Uniq] mode, whose
    bytes are lent to [α]) as blocked at [α]. *)
Definition norm_pat (κ: lft) {𝔄} (p: lpat) (r: prfn 𝔄) : lpat :=
  match r with
  | inl _ => match p with
      | PatOpened κo _ _ => PatUniqBlocked κo
      | PatShrBlocked α _ => PatUniqBlocked α
      | _ => p
      end
  | inr _ => PatUniqBlocked κ
  end.

(** * Byte states ([design_docs/btree-removal.md]; their laws are in [typing/bytes_layout.v])

  The byte state of a region (up to the next pointer) has its bytes, and its marks [bt_rmk]:
  at the positions of the reserved leaves, their current bytes ([bt_marks], the marks at the
  length of the bytes, [None] elsewhere). *)
Record btree := BT { bt_bytes : list fbyte; bt_rmk : list (option fbyte) }.

Definition bt_leaf (bs: list fbyte) : btree := BT bs (replicate (length bs) None).

(** The marks of a tree, at the length of its bytes. *)
Definition bt_marks (t: btree) : list (option fbyte) :=
  take (length (bt_bytes t)) (bt_rmk t ++ replicate (length (bt_bytes t)) None).

Global Instance btree_inhabited : Inhabited btree := populate (bt_leaf []).

(** * States *)

(** The state of the pinned body of a unique borrow: a pattern, a refinement, and the byte
    state of the body ([cpd_body]). *)
Definition ltype_state : Type := (lpat * {𝔄 : syn_type & prfn 𝔄} * proph btree)%type.

Definition lstate_t {𝔄} (p: lpat) (r: prfn 𝔄) (tπ: proph btree) : ltype_state :=
  (p, existT 𝔄 r, tπ).

(** A state at the constant leaf tree (the tree is not read at a leaf refinement). *)
Definition lstate {𝔄} (p: lpat) (r: prfn 𝔄) : ltype_state := lstate_t p r (λ _, bt_leaf []).

(** The trivial state: an unblocked place at a current value. *)
Definition lstate_triv {𝔄} (x: ~~𝔄) : ltype_state := lstate PatLeaf (inl (PlaceIn x)).

Lemma lstate_t_inj {𝔄} (p p': lpat) (r r': prfn 𝔄) tπ tπ' :
  lstate_t p r tπ = lstate_t p' r' tπ' → p = p' ∧ r = r' ∧ tπ = tπ'.
Proof.
  rewrite /lstate_t. intros Heq. split; [exact (f_equal (fst ∘ fst) Heq)|].
  split; [|exact (f_equal snd Heq)].
  apply (Eqdep_dec.inj_pair2_eq_dec _ syn_type_beq_dec). exact (f_equal (snd ∘ fst) Heq).
Qed.

