(** * Place expressions: MiniRust's evaluation of places

  MiniRust's [PlaceExpr] ([spec/lang/syntax.md]) and its evaluation [eval_place]
  ([spec/lang/step/expressions.md]) for VerusBelt's places
  ([design_docs/place-expressions.md]). A place context [pctx] of [typing/lpath.v] is
  translated to a [place_expr] ([pctx_place]); a place expression is evaluated, by structural
  recursion, to the pair of its address ([pe_place_a], MiniRust's [place.ptr.thin_pointer]) or
  of the pointer to it ([pe_place_p], MiniRust's [place.ptr]) and MiniRust's flag
  [place.aligned], computed at each dereference from the layout of the referent and kept by
  the projections. An access uses the address after the check of the flag ([pe_addr]: stuck
  if the place is not aligned), [AddrOf] the pointer and ignores the flag ([pe_ptr]). Every step
  decides from its own type whether its pointer is fat (of kind [MKLen]) or thin: a pointer
  stored in memory is loaded at the kind of its own referent ([PEDeref]), a field keeps the
  metadata only if it is the unsized tail of a struct ([PEField] of kind [MKLen], MiniRust's
  [widen(root.ptr.metadata)]), and the other steps drop it ([widen(None)]).

  The weakest precondition of these programs is [pe_wp]: the WPs of the root and of the loads,
  and the obligation of each dereference that its flag [aligned] is [true] ([pe_dok]), with a
  flag [m] (the pointer of the place, with its metadata, is evaluated, not only its address)
  that is the only difference between the two programs ([wp_pe_place], one induction). A place
  can be rooted at the evaluation of another place ([PELocal]), so that a program on a place
  can be split at any step. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export ltype.

(** ** Syntax *)

(** MiniRust's [PlaceExpr] for VerusBelt's places: the steps of a place, the root innermost.
    [k] is the metadata kind of the referent of the step. *)
Inductive place_expr : Type :=
(** An evaluated place (MiniRust's [Local], whose place is known): [e] evaluates to the pair
    of the address of the place (or of the pointer to it) and its flag [aligned]. *)
| PELocal (e: expr)
(** A value root: the pointer value [e], dereferenced without a load (see [PEDeref]). *)
| PEVal (e: expr)
(** [Deref {operand: Load {source: p}}]: the referent, of kind [k], of the pointer stored at
    the place [p] (of the value [e] itself for [p = PEVal e]); [Some ls]: the layout of the
    referent (MiniRust's [ty.layout], for the flag [aligned]); [None]: the root of a place at
    an address ([PEAt]). *)
| PEDeref (k: meta_kind) (ols: option lay_strategy) (p: place_expr)
(** [Field]: at the offset [offset]; [k ≠ MKThin]: an unsized tail, which keeps the metadata of
    [p]. *)
| PEField (offset: nat) (k: meta_kind) (p: place_expr)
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
| PEAsArray (p: place_expr)
(** [Field] of the unsized tail of a struct whose tail has a trait object: at the end [hend]
    of the head rounded up to the alignment of the tail, of layout [ls], at the metadata of [p]
    (MiniRust's [sized_head_layout.tail_offset(compute_align(tail, root.ptr.metadata))], which
    reads the vtable); it keeps the metadata, of kind [MKVtable]. *)
| PETail (hend: nat) (ls: lay_strategy) (p: place_expr)
(** [Index]: the element [px] of the slice [p], of elements of size [sz], at the offset [px]
    times [sz] (MiniRust's [eval_place] of [PlaceExpr::Index],
    [MiniRust link, expressions.md](https://github.com/minirust/minirust/blob/063d784186d3252bee242217f218223205c0b568/spec/lang/step/expressions.md#L301-L327)).
    The index is checked against the length of the slice, read from the metadata of the
    pointer to [p] ([pe_wp] at the flag [true], as [PESubR]): the program is stuck if [index >=
    length] (MiniRust: UB); the index is a [usize], so it is not negative. Deviation: the
    offset is [OffsetOp], not [ptr_offset_inbounds], as for [PESubR]. The index is not an
    [EndLength] split ([pe_wp]). *)
| PEIndex (px: plen) (sz: nat) (p: place_expr).

(** The place at the address [e]: the referent of the thin pointer [e], aligned (MiniRust's
    [Local]). *)
Notation PEAt e := (PEDeref MKThin None (PEVal e)).

(** A pointer step to a referent of type [𝔄]: of the metadata kind of [𝔄], with its layout for
    the flag [aligned]. *)
Notation PEPtr 𝔄 r := (PEDeref (syn_kind 𝔄) (Some (lm_strategy (syn_meta 𝔄))) r).

(** The metadata kind of a place. *)
Definition pe_kind (p: place_expr) : meta_kind :=
  match p with
  | PEDeref k _ _ | PEField _ k _ => k
  | PESubL _ _ | PESubR _ _ _ | PEUnsize _ _ => MKLen
  | PETail _ _ _ => MKVtable
  | PELocal _ | PEVal _ | PEDowncast _ _ | PEElem _ | PEAsArray _ | PEIndex _ _ _ => MKThin
  end.

(** ** Programs *)

(** The address of the referent of a pointer value [v] of kind [k] (MiniRust's
    [thin_pointer]): the value itself, or the thin pointer of a wide pointer
    ([GetThinPointer]). *)
Definition ptr_addr (k: meta_kind) (v: expr) : expr :=
  match k with MKThin => v | MKLen | MKVtable => UnOp ThinPtrOp v end.

(** The number of elements [px]: a constant, its path (a closed expression, [px_closed],
    which evaluates to the length: a path whose length is owned has a value, [px_ok]), or, for
    [EndLength k], the length of the split slice less [k], from the pointer ["f"] to the split
    slice (bound by the programs of [PESubL] and [PESubR]). *)
Definition px_cnt (px: plen) : expr :=
  match px with
  | ConstLength n => #n
  | VariableLength p => p
  | EndLength k => BinOp (IntOp ISub usize) (UnOp MetaOp "f") #k
  end.

(** The offset of the right part of a split slice of elements of size [sz]: [px] times
    [sz]. *)
Definition px_expr (px: plen) (sz: nat) : expr :=
  match px with
  | ConstLength n => #(n * sz)%nat
  | VariableLength p => (p * #sz)%E
  | EndLength k => (BinOp (IntOp ISub usize) (UnOp MetaOp "f") #k * #sz)%E
  end.

(** MiniRust's [Load {source: q}] of a pointer of kind [k] ([q] is a place, or a value
    root). *)
Definition pe_load (k: meta_kind) (pa: expr) (q: place_expr) : expr :=
  match q with PEVal e => e | _ => Load Na1Ord (ptr_mty k) pa end.

(** MiniRust's [ptr.widen(root.ptr.metadata)] after the offset [offset] of a field, for a
    metadata of kind [k]: the pointer [v] is evaluated once; the wide pointer is raw. *)
Definition widen (k: meta_kind) (v offset: expr) : expr :=
  (let: "f" := v in
   BinOp (ConstructWideOp (PTRaw k)) (UnOp ThinPtrOp "f" +ₗ offset) (UnOp MetaOp "f"))%E.

(** The pointer [v] to a slice, without its first [px] elements of size [sz]. *)
Definition sub_ptr (v: expr) (px: plen) (sz: nat) : expr :=
  (let: "f" := v in
   BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f" +ₗ px_expr px sz)
     (BinOp (IntOp ISub usize) (UnOp MetaOp "f") (px_cnt px)))%E.

(** The address of the element [px] of the slice of elements of size [sz] at the wide pointer
    [v]: stuck unless the index is below the length (the metadata of [v]; MiniRust's [if index
    < 0 || index >= count { throw_ub!(…) }]). *)
Definition index_ptr (v: expr) (px: plen) (sz: nat) : expr :=
  (let: "f" := v in
   if: px_cnt px < UnOp MetaOp "f" then UnOp ThinPtrOp "f" +ₗ px_expr px sz else stuck_term)%E.

(** MiniRust's [compute_align(layout, ptr.metadata)] of a referent of layout [ls], from the
    pointer [d] to it: the static alignment of a sized type or of a slice, otherwise
    [ComputeAlign] of the metadata of [d] ([AlignOfOp], which reads the vtable of a trait
    object). *)
Definition pe_align (ls: lay_strategy) (d: expr) : expr :=
  match ls with
  | LSSized _ al | LSSlice _ al => #al
  | LSDyn | LSTail _ _ => UnOp (AlignOfOp ls) (UnOp MetaOp d)
  end.

(** MiniRust's [tail_offset] of a head of end [hend] for a tail of the alignment computed by
    [ea]: [hend] rounded up to it, as [align_up], by integer operations on [usize]. *)
Definition tail_offset_of_align (hend: nat) (ea: expr) : expr :=
  (let: "t" := ea in
   BinOp (IntOp IAdd usize) #hend
     (BinOp (IntOp IRem usize)
        (BinOp (IntOp ISub usize) "t" (BinOp (IntOp IRem usize) #hend "t")) "t"))%E.
Global Arguments tail_offset_of_align : simpl never.

(** The tail offset of a tail of layout [ls], from the pointer [d] to the struct: at
    [compute_align] of the tail ([pe_align]). *)
Definition tail_offset (hend: nat) (ls: lay_strategy) (d: expr) : expr :=
  tail_offset_of_align hend (pe_align ls d).
Global Arguments tail_offset : simpl never.

(** MiniRust's flag [aligned] of the place of the referent of the pointer [d] of kind [k]
    ([eval_place] of [Deref]): whether the address is aligned to the alignment of the referent,
    of layout [ls] ([Some ls]); [true] at the root of a place at an address ([None], [PEAt],
    MiniRust's [Local]). *)
Definition pe_aligned (k: meta_kind) (ols: option lay_strategy) (d: expr) : expr :=
  match ols with
  | None => #true
  | Some ls => BinOp AlignedOp (ptr_addr k d) (pe_align ls d)
  end.

(** MiniRust's [Deref]: the pointer [e] (of kind [k]: the pointer loaded from its place, or the
    value of a value root) and the flag [aligned] of its referent; the address of the referent
    ([pe_deref_a]) or the pointer ([pe_deref_p]). *)
Notation pe_deref_a k ols e :=
  (let: "d" := e in MkTuple [ptr_addr k "d"; pe_aligned k ols "d"])%E.
Notation pe_deref_p k ols e := (let: "d" := e in MkTuple ["d"; pe_aligned k ols "d"])%E.

(** A projection [e'] of the pointer [Proj 0 "a"] of a place evaluated by [e]: the flag
    [aligned] is kept. *)
Notation pe_then e e' := (let: "a" := e in MkTuple [e'; Proj 1 "a"])%E.

(** MiniRust's [if !place.aligned { throw_ub!(…) }] of an access: the address of a place from
    its evaluation [e] (the pair of its address and its flag [aligned]); stuck if the place is
    not aligned. *)
Notation pe_check e := (let: "p" := e in if: Proj 1 "p" then Proj 0 "p" else stuck_term)%E.

(** MiniRust's [eval_place]: the evaluation of a place to the pair of its address
    ([pe_place_a], MiniRust's [place.ptr.thin_pointer]) or of its pointer ([pe_place_p],
    MiniRust's [place.ptr]: thin or wide by the kind of the place) and its flag [aligned],
    which is computed at each dereference and kept by the projections. A pointer stored in
    memory is loaded from the checked address of its place ([pe_check]), as MiniRust's
    [Load {source}] does. An [EndLength] split reads the metadata of the split slice: its parts
    are computed from the pointer ["f"] to it. *)
Fixpoint pe_place_a (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEVal e => MkTuple [e; #true]  (* junk: a value root is not in memory *)
  | PEDeref k ols q => pe_deref_a k ols (pe_load k (pe_check (pe_place_a q)) q)
  | PEField offset _ q => pe_then (pe_place_a q) (Proj 0 "a" +ₗ #offset)
  | PEDowncast _ q | PESubL _ q | PEElem q | PEUnsize _ q | PEAsArray q => pe_place_a q
  | PESubR px sz q =>
      if px_end px then
        pe_then (pe_place_p q) (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ px_expr px sz)
      else pe_then (pe_place_a q) (Proj 0 "a" +ₗ px_expr px sz)
  | PETail hend ls q =>
      pe_then (pe_place_p q) (let: "f" := Proj 0 "a" in UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f")
  | PEIndex px sz q => if px_end px then pe_place_a q else pe_then (pe_place_p q) (index_ptr (Proj 0 "a") px sz)
  end
with pe_place_p (p: place_expr) : expr :=
  match p with
  | PELocal e => e
  | PEVal e => MkTuple [e; #true]
  | PEDeref k ols q => pe_deref_p k ols (pe_load k (pe_check (pe_place_a q)) q)
  | PEField offset MKThin q => pe_then (pe_place_a q) (Proj 0 "a" +ₗ #offset)
  | PEField offset ((MKLen | MKVtable) as k) q => pe_then (pe_place_p q) (widen k (Proj 0 "a") #offset)
  | PEDowncast _ q | PEElem q | PEAsArray q => pe_place_a q
  | PESubL px q =>
      if px_end px then
        pe_then (pe_place_p q)
          (let: "f" := Proj 0 "a" in BinOp (ConstructWideOp (PTRaw MKLen)) (UnOp ThinPtrOp "f") (px_cnt px))
      else pe_then (pe_place_a q) (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") (px_cnt px))
  | PESubR px sz q => pe_then (pe_place_p q) (sub_ptr (Proj 0 "a") px sz)
  | PEUnsize n q => pe_then (pe_place_a q) (BinOp (ConstructWideOp (PTRaw MKLen)) (Proj 0 "a") #n)
  | PETail hend ls q => pe_then (pe_place_p q) (widen MKVtable (Proj 0 "a") (tail_offset hend ls "f"))
  | PEIndex px sz q => if px_end px then pe_place_a q else pe_then (pe_place_p q) (index_ptr (Proj 0 "a") px sz)
  end.

(** The address of a place for an access (MiniRust's [place.ptr.thin_pointer] after the check
    of [place.aligned]), and the pointer to it ([AddrOf], which ignores [aligned]). *)
Definition pe_addr (p: place_expr) : expr := pe_check (pe_place_a p).
Definition pe_ptr (p: place_expr) : expr := Proj 0 (pe_place_p p).

(** The address of a place ([b = false]) or the pointer to it ([b = true]). *)
Definition pe_prog (b: bool) (p: place_expr) : expr := if b then pe_ptr p else pe_addr p.

(** ** Syntactic lemmas *)

(** A thin place has the same evaluation for its address and its pointer. *)
Lemma pe_place_thin p : pe_kind p = MKThin → pe_place_p p = pe_place_a p.
Proof. destruct p as [| |[] ??|? [] ?| | | | | | | |]; done. Qed.

(** A place that is not a value root: a [PEDeref] of it loads the pointer. *)
Definition pe_nonval (p: place_expr) : Prop := match p with PEVal _ => False | _ => True end.

Lemma pe_val_dec p : {e | p = PEVal e} + {pe_nonval p}.
Proof. destruct p; [right; done|left; by eexists|right; done..]. Qed.

Lemma pe_load_nl k a q : pe_nonval q → pe_load k a q = Load Na1Ord (ptr_mty k) a.
Proof. by destruct q. Qed.

(** A place is closed: its roots are, and the paths of its slice steps ([px_closed]). *)
Fixpoint pe_closed (X: list string) (p: place_expr) : Prop :=
  match p with
  | PELocal e | PEVal e => is_closed X e
  | PESubL px q | PESubR px _ q | PEIndex px _ q => px_closed px ∧ pe_closed X q
  | PEDeref _ _ q | PEField _ _ q | PEDowncast _ q | PEElem q | PEUnsize _ q | PEAsArray q
  | PETail _ _ q =>
      pe_closed X q
  end.

(** The paths of the slice steps of a place are closed. *)
Fixpoint pe_pclosed (p: place_expr) : Prop :=
  match p with
  | PELocal _ | PEVal _ => True
  | PESubL px q | PESubR px _ q | PEIndex px _ q => px_closed px ∧ pe_pclosed q
  | PEDeref _ _ q | PEField _ _ q | PEDowncast _ q | PEElem q | PEUnsize _ q | PEAsArray q
  | PETail _ _ q =>
      pe_pclosed q
  end.

Global Instance px_closed_dec px : Decision (px_closed px).
Proof. destruct px; simpl; apply _. Qed.

(** The programs of the lengths are closed but for the pointer ["f"] of an [EndLength]. *)
Lemma px_expr_closed px sz : px_end px = false → px_closed px → Closed [] (px_expr px sz).
Proof.
  intros He Hc. destruct px as [n|p|k]; rewrite /px_expr /Closed /=; [done| |done].
  rewrite andb_True. done.
Qed.

Lemma px_cnt_closed px : px_end px = false → px_closed px → Closed [] (px_cnt px).
Proof. intros He Hc. destruct px as [n|p|k]; rewrite /px_cnt /Closed /=; done. Qed.

Lemma px_expr_closed_f px sz : px_closed px → Closed ["f"] (px_expr px sz).
Proof.
  intros Hc. destruct px as [n|p|k]; rewrite /px_expr /Closed /=; [done| |done].
  rewrite andb_True. split; [by apply is_closed_weaken_nil|done].
Qed.

Lemma px_cnt_closed_f px : px_closed px → Closed ["f"] (px_cnt px).
Proof.
  intros Hc. destruct px as [n|p|k]; rewrite /px_cnt /Closed /=; [done| |done].
  by apply is_closed_weaken_nil.
Qed.

(** The program of [PEIndex] after the place of the slice ([pe_then]) is closed. *)
Lemma index_ptr_then_closed px sz :
  px_closed px →
  Closed (BAnon :b: [BNamed "a"] +b+ []) (MkTuple [index_ptr (Proj 0 "a") px sz; Proj 1 "a"]).
Proof.
  intros Hc. rewrite /Closed /index_ptr /= !andb_True. split_and!; try done;
    first [eapply is_closed_weaken; [by apply px_cnt_closed_f|set_solver]
          |eapply is_closed_weaken; [by apply px_expr_closed_f|set_solver]].
Qed.

Lemma ptr_addr_closed X k e : is_closed X e → is_closed X (ptr_addr k e).
Proof. by destruct k. Qed.

Lemma pe_load_closed X k a q : pe_closed X q → is_closed X a → is_closed X (pe_load k a q).
Proof. destruct q; simpl; auto. Qed.

Lemma pe_aligned_closed X k ols e : is_closed X e → is_closed X (pe_aligned k ols e).
Proof.
  intros He. destruct ols as [ls|]; simpl; [|done]. rewrite andb_True.
  split; [by apply ptr_addr_closed|]. by destruct ls.
Qed.

Lemma pe_align_closed X ls d : is_closed X d → is_closed X (pe_align ls d).
Proof. by destruct ls. Qed.

Lemma tail_offset_of_align_closed X hend ea : is_closed X ea → is_closed X (tail_offset_of_align hend ea).
Proof. intros Hd. rewrite /tail_offset_of_align /= !andb_True. by split. Qed.

Lemma tail_offset_closed X hend ls d : is_closed X d → is_closed X (tail_offset hend ls d).
Proof. intros Hd. apply tail_offset_of_align_closed. by apply pe_align_closed. Qed.

Lemma pe_deref_body_closed X k ols (b: bool) :
  is_closed ("d" :: X) (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"]).
Proof.
  rewrite /= !andb_True. have ? : is_closed ("d" :: X) "d" by simpl; set_solver.
  split_and!; [destruct b; [done|by apply ptr_addr_closed]|by apply pe_aligned_closed|done].
Qed.

Lemma pe_deref_a_closed X k ols e : is_closed X e → is_closed X (pe_deref_a k ols e).
Proof.
  intros He. rewrite /= andb_True. split; [|by rewrite andb_True]. by apply (pe_deref_body_closed _ _ _ false).
Qed.

Lemma pe_deref_p_closed X k ols e : is_closed X e → is_closed X (pe_deref_p k ols e).
Proof.
  intros He. rewrite /= andb_True. split; [|by rewrite andb_True]. by apply (pe_deref_body_closed _ _ _ true).
Qed.

Lemma pe_check_closed X e : is_closed X e → is_closed X (pe_check e).
Proof. intros He. rewrite /= !andb_True. split_and!; try done; set_solver. Qed.

Lemma pe_then_closed X e e' :
  is_closed X e → is_closed ("a" :: X) e' → is_closed X (pe_then e e').
Proof. intros He Hf. rewrite /= !andb_True. split_and!; try done; set_solver. Qed.

Local Lemma px_closed_f X px sz : px_closed px →
  is_closed ("f" :: X) (px_expr px sz) ∧ is_closed ("f" :: X) (px_cnt px).
Proof.
  intros Hc. split; (eapply is_closed_weaken;
    [first [by apply px_expr_closed_f|by apply px_cnt_closed_f]|set_solver]).
Qed.

Lemma pe_places_closed X p :
  pe_closed X p → is_closed X (pe_place_a p) ∧ is_closed X (pe_place_p p).
Proof.
  have Ha : is_closed ("a" :: X) (Proj 0 "a") by simpl; set_solver.
  induction p as [e|e|k ols q IH|offset k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH|hend ls q IH|px sz q IH];
    cbn [pe_closed pe_place_a pe_place_p];
    intros Hc; [done|rewrite /= !andb_True; done|..];
    try (destruct Hc as [Hpx Hc]; have Hf := λ sz, px_closed_f ("a" :: X) px sz Hpx);
    destruct (IH Hc) as [IHa IHp];
    try (by split); repeat case_match; split;
    try (apply pe_deref_a_closed, pe_load_closed; [done|by apply pe_check_closed]);
    try (apply pe_deref_p_closed, pe_load_closed; [done|by apply pe_check_closed]);
    try done; apply pe_then_closed; try done; rewrite /widen /sub_ptr /index_ptr /= ?andb_True; split_and?; try done;
    try (by apply (proj1 (Hf _))); try (by apply (proj2 (Hf 0)));
    try (by apply is_closed_weaken_nil, px_cnt_closed);
    try (by apply is_closed_weaken_nil, px_expr_closed);
    try (by apply pe_align_closed; set_solver); set_solver.
Qed.

Lemma pe_addr_closed X p : pe_closed X p → is_closed X (pe_addr p).
Proof. intros. apply pe_check_closed, pe_places_closed. done. Qed.

Lemma pe_ptr_closed X p : pe_closed X p → is_closed X (pe_ptr p).
Proof. intros. apply pe_places_closed. done. Qed.

(** ** Substitution *)

(** The substitution in the path of a split. *)
Definition px_subst (x: string) (es: expr) (px: plen) : plen :=
  match px with VariableLength p => VariableLength (subst x es p) | _ => px end.

Lemma px_subst_closed x es px : px_closed px → px_subst x es px = px.
Proof. destruct px as [|p|]; [done| |done]. intros Hc. by rewrite /= is_closed_nil_subst. Qed.

(** The substitution in the roots of a place and in the paths of its slice steps. *)
Fixpoint pe_subst (x: string) (es: expr) (p: place_expr) : place_expr :=
  match p with
  | PELocal e => PELocal (subst x es e)
  | PEVal e => PEVal (subst x es e)
  | PEDeref k ols q => PEDeref k ols (pe_subst x es q)
  | PEField offset k q => PEField offset k (pe_subst x es q)
  | PEDowncast i q => PEDowncast i (pe_subst x es q)
  | PESubL px q => PESubL (px_subst x es px) (pe_subst x es q)
  | PESubR px sz q => PESubR (px_subst x es px) sz (pe_subst x es q)
  | PEElem q => PEElem (pe_subst x es q)
  | PEUnsize n q => PEUnsize n (pe_subst x es q)
  | PEAsArray q => PEAsArray (pe_subst x es q)
  | PETail hend ls q => PETail hend ls (pe_subst x es q)
  | PEIndex px sz q => PEIndex (px_subst x es px) sz (pe_subst x es q)
  end.

Local Lemma subst_let_closed x es (y: string) e1 e2 :
  is_closed [y] e2 → subst x es (Let (BNamed y) e1 e2) = Let (BNamed y) (subst x es e1) e2.
Proof.
  intros He.
  change (subst x es (Let (BNamed y) e1 e2)) with
    (App (subst x es (Rec BAnon [BNamed y] e2)) [subst x es e1]).
  rewrite (is_closed_nil_subst (Rec BAnon [BNamed y] e2)); [done|exact He].
Qed.

Local Lemma subst_pe_check x es e : subst x es (pe_check e) = pe_check (subst x es e).
Proof. by rewrite subst_let_closed. Qed.

Local Lemma subst_pe_then x es e e' :
  is_closed ["a"] e' → subst x es (pe_then e e') = pe_then (subst x es e) e'.
Proof.
  intros He. rewrite subst_let_closed //. rewrite /= !andb_True. split_and!; try done; set_solver.
Qed.

Local Lemma subst_pe_deref_a x es k ols e :
  subst x es (pe_deref_a k ols e) = pe_deref_a k ols (subst x es e).
Proof. apply subst_let_closed, (pe_deref_body_closed [] k ols false). Qed.

Local Lemma subst_pe_deref_p x es k ols e :
  subst x es (pe_deref_p k ols e) = pe_deref_p k ols (subst x es e).
Proof. apply subst_let_closed, (pe_deref_body_closed [] k ols true). Qed.

(** [subst] computes in the proofs below. *)
Local Arguments subst : simpl nomatch.

Local Lemma subst_var_ne x es (y: string) : y ≠ x → subst x es (Var y) = Var y.
Proof.
  intros. change (subst x es (Var y)) with (if bool_decide (y = x) then es else Var y).
  by rewrite bool_decide_false.
Qed.

(** A substitution of a variable other than the bound ["a"] goes into the projection. *)
Local Lemma subst_pe_then_ne x es e e' :
  x ≠ "a" → subst x es (pe_then e e') = pe_then (subst x es e) (subst x es e').
Proof.
  intros Hx. simpl. rewrite bool_decide_true; [|split; [done|rewrite elem_of_list_singleton; congruence]].
  simpl. by rewrite (subst_var_ne _ _ "a").
Qed.

(** The substitution in the program of a projection of a slice step, at a variable other than
    the bound ["a"] and ["f"]. *)
Local Ltac pe_ne := repeat (simpl; first
  [ rewrite (subst_var_ne _ _ "a"); [|congruence]
  | rewrite (subst_var_ne _ _ "f"); [|congruence]
  | rewrite (bool_decide_true (BNamed _ ≠ BAnon ∧ BNamed _ ∉ [BNamed "f"]));
      [|split; [done|rewrite elem_of_list_singleton; congruence]] ]).

(** A substitution in a place program is a substitution in the roots of the place and in the
    paths of its slice steps ([pe_subst]), if the variable is not one of the variables ["a"]
    and ["f"] bound around the paths, or if the paths are closed. *)
Local Ltac pe_cl Hf := rewrite /index_ptr /= ?andb_True; repeat (first [done | split | set_solver |
  apply (proj1 (Hf _)) | apply (proj2 (Hf 0)) | (apply is_closed_weaken_nil, px_cnt_closed; done) |
  (apply is_closed_weaken_nil, px_expr_closed; done)]).

Definition pe_subst_ok (x: string) (p: place_expr) : Prop := (x ≠ "a" ∧ x ≠ "f") ∨ pe_pclosed p.

Lemma pe_place_subst x es p :
  pe_subst_ok x p →
  subst x es (pe_place_a p) = pe_place_a (pe_subst x es p) ∧
  subst x es (pe_place_p p) = pe_place_p (pe_subst x es p).
Proof.
  rewrite /pe_subst_ok.
  induction p as [e|e|k ols q IH|offset k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH|hend ls q IH|px sz q IH];
    cbn [pe_subst pe_place_a pe_place_p pe_pclosed]; intros Hx; [done|done|..];
    (destruct IH as [IHa IHp]; [naive_solver|]).
  - have Hl : subst x es (pe_load k (pe_check (pe_place_a q)) q) =
      pe_load k (pe_check (pe_place_a (pe_subst x es q))) (pe_subst x es q).
    { destruct q; cbn [pe_load pe_subst]; try done;
      change (subst ?x ?es (Load ?o ?m ?E)) with (Load o m (subst x es E));
      rewrite subst_pe_check IHa //. }
    split; [rewrite subst_pe_deref_a|rewrite subst_pe_deref_p]; by rewrite Hl.
  - have Hf := λ sz, px_closed_f ["a"] (ConstLength 0) sz I.
    destruct k; split; rewrite subst_pe_then ?IHa ?IHp //; pe_cl Hf.
  - by split.
  - have [Hc|[Hxa Hxf]] : px_closed px ∨ (x ≠ "a" ∧ x ≠ "f") by naive_solver.
    + rewrite (px_subst_closed _ _ _ Hc). have Hf := λ sz, px_closed_f ["a"] px sz Hc.
      split; [done|]. case_match; rewrite subst_pe_then ?IHa ?IHp //; pe_cl Hf.
    + split; [done|]. destruct px; cbn [px_end px_subst];
        rewrite subst_pe_then_ne // ?IHa ?IHp /px_cnt; pe_ne; done.
  - have [Hc|[Hxa Hxf]] : px_closed px ∨ (x ≠ "a" ∧ x ≠ "f") by naive_solver.
    + rewrite (px_subst_closed _ _ _ Hc). have Hf := λ sz, px_closed_f ["a"] px sz Hc.
      split; [|rewrite subst_pe_then ?IHp //; pe_cl Hf].
      case_match; rewrite subst_pe_then ?IHa ?IHp //; pe_cl Hf.
    + destruct px; cbn [px_end px_subst];
        split; rewrite subst_pe_then_ne // ?IHa ?IHp /sub_ptr /px_expr /px_cnt; pe_ne; done.
  - by split.
  - have Hf := λ sz, px_closed_f ["a"] (ConstLength 0) sz I.
    split; [done|]. rewrite subst_pe_then ?IHa //; pe_cl Hf.
  - by split.
  - have Hf := λ sz, px_closed_f ["a"] (ConstLength 0) sz I.
    split; rewrite subst_pe_then ?IHp //; pe_cl Hf; rewrite /widen /= ?andb_True;
      split_and?; try done; try set_solver; apply pe_align_closed; set_solver.
  - have [Hc|[Hxa Hxf]] : px_closed px ∨ (x ≠ "a" ∧ x ≠ "f") by naive_solver.
    + rewrite (px_subst_closed _ _ _ Hc). have Hf := λ sz, px_closed_f ["a"] px sz Hc.
      split; case_match; rewrite ?subst_pe_then ?IHa ?IHp //; pe_cl Hf.
    + destruct px; cbn [px_end px_subst];
        split; rewrite ?subst_pe_then_ne // ?IHa ?IHp /index_ptr /px_expr /px_cnt; pe_ne; done.
Qed.

Lemma pe_addr_subst x es p :
  pe_subst_ok x p → subst x es (pe_addr p) = pe_addr (pe_subst x es p).
Proof. intros Hx. by rewrite /pe_addr subst_pe_check (proj1 (pe_place_subst x es p Hx)). Qed.

Lemma pe_ptr_subst x es p :
  pe_subst_ok x p → subst x es (pe_ptr p) = pe_ptr (pe_subst x es p).
Proof.
  intros Hx. rewrite /pe_ptr. change (subst x es (Proj 0 ?E)) with (Proj 0 (subst x es E)).
  by rewrite (proj2 (pe_place_subst x es p Hx)).
Qed.

(** Short notations for places (in example programs): [p .*{𝔄}] the referent, of type [𝔄], of
    the pointer at the place [p] (or of the value root [p = PEVal e]; [PEPtr]); [p .[offset]] the
    field at the offset [offset] of a thin place; [p .[offset; k]] a field of metadata kind [k];
    [p .as[i]] the variant [i] ([PEDowncast]). *)
Notation "p .*{ 𝔄 }" := (PEPtr 𝔄 p) (at level 1, left associativity, format "p .*{ 𝔄 }").
Notation "p .[ offset ]" := (PEField offset MKThin p) (at level 1, left associativity, format "p .[ offset ]").
Notation "p .[ offset ; k ]" := (PEField offset k p)
  (at level 1, left associativity, format "p .[ offset ;  k ]").
Notation "p .as[ i ]" := (PEDowncast i p) (at level 1, left associativity, format "p .as[ i ]").

(** The address of a place is not a value. *)
Lemma pe_addr_not_val p : to_val (pe_addr p) = None.
Proof. done. Qed.

(** ** Weakest preconditions *)

(** The value of the evaluation of an aligned place to the value [w] (its address or its
    pointer). *)
Notation pe_tupv w := (MLitV (VTuple [w; VBool true])).

Section pe_wp.
  Context `{!lrustGS Σ}.

  (** The obligation of a dereference of a pointer of kind [k] to a referent of layout [ls] at
      [l] with the metadata [pm]: the flag [aligned] evaluates to [true] ([pe_aligned]; the
      alignment of the referent, and the vtable of a trait object). *)
  Definition pe_dok (E: coPset) (k: meta_kind) (ls: lay_strategy) (l: thin_ptr) (pm: ptr_meta) : iProp Σ :=
    WP pe_aligned k (Some ls) (MLit (ptr_value l pm)) @ E {{ v, ⌜v = #true⌝ }}%I.

  (** The obligation of a dereference of kind [k] and layout [ols] ([True] at the root of a
      place at an address). *)
  Definition pe_dokm (E: coPset) (k: meta_kind) (ols: option lay_strategy) (l: thin_ptr) (pm: ptr_meta) : iProp Σ :=
    match ols with None => True | Some ls => pe_dok E k ls l pm end.

  (** The obligation of the tail step [PETail _ ls] of a struct at [l] with the metadata [pm]:
      the alignment [a] of the tail is computed ([pe_align]; the vtable of a trait object). *)
  Definition pe_tok (E: coPset) (ls: lay_strategy) (l: thin_ptr) (pm: ptr_meta) (a: nat) : iProp Σ :=
    WP pe_align ls (MLit (ptr_value l pm)) @ E {{ v, ⌜v = #a⌝ }}%I.

  Lemma pe_dokm_intro E k ols l pm (P: iProp Σ) :
    pe_dokm E k ols l pm -∗ P -∗ match ols with None => P | Some ls => pe_dok E k ls l pm ∗ P end.
  Proof. destruct ols; [iIntros "$ $"|by iIntros "_ $"]. Qed.

  (** The weakest precondition of the evaluation of the place [p] to a location and a metadata,
      in terms of the WPs of its root and of its loads, and of the obligations of its
      dereferences ([pe_dok]). [m]: the metadata of [p] is needed (for [pe_ptr], not for
      [pe_addr]); the pure conditions guarded by [m] are those of the metadata computations of
      [pe_ptr]; an evaluated root ([PELocal]) evaluates to the pointer for [m], to the address
      otherwise. An [EndLength] split needs the metadata of the split slice, for the address of
      its right part and for the pointer of its left part. *)
  Fixpoint pe_wp (m: bool) (E: coPset) (p: place_expr) (Φ: thin_ptr → ptr_meta → iProp Σ) : iProp Σ :=
    match p with
    | PELocal e => WP e @ E {{ v, ∃ l pm, ⌜v = pe_tupv (if m then ptr_value l pm else VPtr l)⌝ ∗ Φ l pm }}
    | PEVal e => WP e @ E {{ v, ∃ l: thin_ptr, ⌜v = #l⌝ ∗ Φ l PMThin }}
    | PEDeref k ols q =>
        let Ψ := (λ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
          match ols with None => Φ l pm | Some ls => pe_dok E k ls l pm ∗ Φ l pm end)%I in
        match q with
        | PEVal e => WP e @ E {{ Ψ }}
        | _ => pe_wp false E q (λ l _, WP Load Na1Ord (ptr_mty k) #l @ E {{ Ψ }})
        end
    | PEField offset k q =>
        pe_wp (m && bool_decide (k ≠ MKThin)) E q (λ l pm,
          ⌜m → k ≠ MKThin → pm_kind pm = k⌝ ∗
          Φ (l +ₗ offset) (if k is MKThin then PMThin else pm))
    | PEDowncast _ q | PEElem q | PEAsArray q => pe_wp false E q (λ l _, Φ l PMThin)
    | PESubL px q => ⌜px_closed px⌝ ∗ pe_wp (m && px_end px) E q (λ l pm, ⌜m → px_ok px⌝ ∗
        ⌜m && px_end px → ∃ n', pm = PMLen n' ∧ px_len px n' ≤ n' ∧ int_in_range usize n'⌝ ∗
        Φ l (PMLen (px_len px (match pm with PMLen n => n | _ => 0 end))))
    | PESubR px sz q => ⌜px_closed px⌝ ∗
        pe_wp (m || px_end px) E q (λ l pm, let n := match pm with PMLen n => n | _ => 0 end in
          ⌜px_ok px⌝ ∗
          ⌜m || px_end px → ∃ n', pm = PMLen n' ∧ px_len px n' ≤ n' ∧ int_in_range usize n'⌝ ∗
          Φ (l +ₗ (px_len px n * sz)%nat) (PMLen (n - px_len px n)))
    | PEUnsize n q => pe_wp false E q (λ l _, Φ l (PMLen n))
    | PETail hend ls q =>
        pe_wp true E q (λ l pm, ⌜pm_kind pm = MKVtable⌝ ∗ ∃ a: nat,
          ⌜(0 < a)%nat ∧ int_in_range usize (hend + a)%nat⌝ ∗ pe_tok E ls l pm a ∗
          Φ (l +ₗ align_up hend a) pm)
    | PEIndex px sz q => ⌜px_closed px ∧ px_end px = false⌝ ∗
        pe_wp true E q (λ l pm, ⌜px_ok px⌝ ∗ ⌜∃ n, pm = PMLen n ∧ px_len px 0 < n⌝ ∗
          Φ (l +ₗ (px_len px 0 * sz)%nat) PMThin)
    end%I.

  Lemma pe_wp_mono m E p Φ Ψ :
    (∀ l pm, Φ l pm -∗ Ψ l pm) -∗ pe_wp m E p Φ -∗ pe_wp m E p Ψ.
  Proof.
    iIntros "HΦ". iInduction p as [e|e|k ols q|offset k q|i q|px q|px sz q|q|n q|q|hend ls q|px sz q] "IH" forall (m Φ Ψ);
      simpl.
    - iIntros "WP". iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & -> & H)".
      iExists l, pm. iSplit; [done|]. by iApply "HΦ".
    - iIntros "WP". iApply (wp_wand with "WP"). iIntros (v) "(%l & -> & H)".
      iExists l. iSplit; [done|]. by iApply "HΦ".
    - iAssert (∀ v, (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
          match ols with None => Φ l pm | Some ls => pe_dok E k ls l pm ∗ Φ l pm end) -∗
        (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
          match ols with None => Ψ l pm | Some ls => pe_dok E k ls l pm ∗ Ψ l pm end))%I
        with "[HΦ]" as "HΨ".
      { iIntros (v) "(%l & %pm & % & H)". iExists l, pm. iSplit; [done|].
        destruct ols; [iDestruct "H" as "[$ H]"|]; by iApply "HΦ". }
      destruct q; [|iIntros "WP"; iApply (wp_wand with "WP"); iApply "HΨ"|..];
        iApply "IH"; iIntros (l pm) "WP"; iApply (wp_wand with "WP"); iApply "HΨ".
    - iApply "IH". iIntros (l pm) "[$ H]". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iIntros "[$ H]". iApply ("IH" with "[HΦ] H"). iIntros (l pm) "($ & $ & H)". by iApply "HΦ".
    - iIntros "[$ H]". iApply ("IH" with "[HΦ] H"). iIntros (l pm) "($ & $ & H)". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "H". by iApply "HΦ".
    - iApply "IH". iIntros (l pm) "($ & %a & % & T & H)". iExists a. iFrame "T". iSplit; [done|].
      by iApply "HΦ".
    - iIntros "[$ H]". iApply ("IH" with "[HΦ] H"). iIntros (l pm) "($ & $ & H)". by iApply "HΦ".
  Qed.

  (** The postcondition of [pe_wp] is under the WP of the root or of a load: it may update. *)
  Lemma pe_wp_fupd m E p Φ :
    pe_wp m E p (λ l pm, |={E}=> Φ l pm) -∗ pe_wp m E p Φ.
  Proof.
    iInduction p as [e|e|k ols q|offset k q|i q|px q|px sz q|q|n q|q|hend ls q|px sz q] "IH" forall (m Φ); simpl.
    - iIntros "WP". iApply wp_fupd. iApply (wp_wand with "WP").
      iIntros (v) "(%l & %pm & -> & >H) !>". iExists l, pm. by iFrame.
    - iIntros "WP". iApply wp_fupd. iApply (wp_wand with "WP").
      iIntros (v) "(%l & -> & >H) !>". iExists l. by iFrame.
    - iAssert (∀ v, (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
          match ols with None => |={E}=> Φ l pm | Some ls => pe_dok E k ls l pm ∗ |={E}=> Φ l pm end) ={E}=∗
        (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
          match ols with None => Φ l pm | Some ls => pe_dok E k ls l pm ∗ Φ l pm end))%I as "HΨ".
      { iIntros (v) "(%l & %pm & % & H)". destruct ols; [iDestruct "H" as "[D >H]"|iMod "H"];
          iModIntro; iExists l, pm; by iFrame. }
      destruct q; [|iIntros "WP"; iApply wp_fupd; iApply (wp_wand with "WP"); iApply "HΨ"|..];
        iApply pe_wp_mono; iIntros (l pm) "WP"; iApply wp_fupd; iApply (wp_wand with "WP"); iApply "HΨ".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H"). iIntros (l pm) "[$ $]".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iIntros "[$ H]". iApply "IH". iApply (pe_wp_mono with "[] H"). iIntros (l pm) "($ & $ & $)".
    - iIntros "[$ H]". iApply "IH". iApply (pe_wp_mono with "[] H"). iIntros (l pm) "($ & $ & $)".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iIntros "H". iApply "IH". iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "(% & %a & % & T & >H) !>". iSplit; [done|]. iExists a. by iFrame.
    - iIntros "[$ H]". iApply "IH". iApply (pe_wp_mono with "[] H"). iIntros (l pm) "($ & $ & $)".
  Qed.

  (** The flag of [pe_wp] at equal booleans. *)
  Lemma pe_wp_flag_eq (m1 m2: bool) {E p Φ} : m1 = m2 → pe_wp m1 E p Φ -∗ pe_wp m2 E p Φ.
  Proof. intros ->. by iIntros "$". Qed.

  (** A thin place that is not an evaluated root: its metadata is [PMThin], and the flag does
      not matter. *)
  Lemma pe_wp_thin (m1 m2: bool) E p Φ :
    pe_kind p = MKThin → (∀ e, p ≠ PELocal e) →
    pe_wp m1 E p Φ -∗ pe_wp m2 E p (λ l pm, ⌜pm = PMThin⌝ ∗ Φ l pm).
  Proof.
    destruct p as [e|e|k ols q|offset k q|i q|px q|px sz q|q|n q|q|hend ls q|px sz q]; cbn [pe_kind pe_wp];
      intros Hk Hl; try done; try (exfalso; by apply (Hl e)); iIntros "H".
    - iApply (wp_wand with "H"). iIntros (v) "(%l & -> & H)". iExists l. by iFrame.
    - subst k. iAssert (∀ v, (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = MKThin⌝ ∗
          match ols with None => Φ l pm | Some ls => pe_dok E MKThin ls l pm ∗ Φ l pm end) -∗
        (∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = MKThin⌝ ∗
          match ols with None => ⌜pm = PMThin⌝ ∗ Φ l pm
          | Some ls => pe_dok E MKThin ls l pm ∗ ⌜pm = PMThin⌝ ∗ Φ l pm end))%I as "HΨ".
      { iIntros (v) "(%l & %pm & [% %Hpm] & H)". iExists l, pm. iSplit; [done|].
        destruct pm; try done. destruct ols; [iDestruct "H" as "[$ $]"|]; by iFrame. }
      destruct q; [|by iApply (wp_wand with "H")|..];
        iApply (pe_wp_mono with "[] H"); iIntros (l pm) "WP"; by iApply (wp_wand with "WP").
    - subst k. rewrite bool_decide_false; [|by intros ?]. rewrite !andb_false_r.
      iApply (pe_wp_mono with "[] H"). iIntros (l pm) "[_ H]". iSplit; [by iPureIntro; intros _ []|].
      by iFrame.
    - iApply (pe_wp_mono with "[] H"). iIntros (l pm) "H". by iFrame.
    - iApply (pe_wp_mono with "[] H"). iIntros (l pm) "H". by iFrame.
    - iApply (pe_wp_mono with "[] H"). iIntros (l pm) "H". by iFrame.
    - iDestruct "H" as "[$ H]". iApply (pe_wp_mono with "[] H"). iIntros (l pm) "($ & $ & H)". by iFrame.
  Qed.

  Lemma pe_wp_deref_nl m E k ols q Φ :
    pe_nonval q →
    pe_wp m E (PEDeref k ols q) Φ = pe_wp false E q (λ l _, WP Load Na1Ord (ptr_mty k) #l @ E
      {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
        match ols with None => Φ l pm | Some ls => pe_dok E k ls l pm ∗ Φ l pm end }})%I.
  Proof. by destruct q. Qed.

  (** *** The steps of the programs *)

  Lemma wp_proj_val E i (vs: list Value) v (Φ: val → iProp Σ) :
    vs !! i = Some v → Φ (MLitV v) -∗ WP Proj i (MLit (VTuple vs)) @ E {{ Φ }}.
  Proof.
    iIntros (Hv) "H". eapply (tac_wp_pure []); [apply (pure_proj i vs v)|done|tc_solve|].
    simpl. by iApply wp_value.
  Qed.

  Lemma wp_mk_tuple_val E (vs: list Value) (Φ: val → iProp Σ) :
    Φ (MLitV (VTuple vs)) -∗ WP MkTuple (MLit <$> vs) @ E {{ Φ }}.
  Proof.
    iIntros "H". eapply (tac_wp_pure []); [apply (pure_mk_tuple vs)|done|tc_solve|].
    simpl. by iApply wp_value.
  Qed.

  Lemma wp_let_val E x (v: Value) e (Φ: val → iProp Σ) :
    Closed (BAnon :b: [x] +b+ []) e →
    WP subst' x (MLit v) e @ E {{ Φ }} -∗ WP (let: x := MLit v in e) @ E {{ Φ }}.
  Proof.
    iIntros (He) "H". eapply (tac_wp_pure []);
      [apply (pure_rec _ BAnon [x] e); [done|by constructor; [exists (MLitV v)|constructor]|done|done]
      |done|tc_solve|].
    by iApply "H".
  Qed.

  Lemma wp_ptr_addr E k e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗ Φ #l }} -∗
    WP ptr_addr k e @ E {{ Φ }}.
  Proof.
    iIntros "WP". destruct k; simpl.
    - iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      by destruct pm.
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      destruct pm as [|n|]; [done| |done]. eapply (tac_wp_pure []); [apply pure_thin_wptr|done|tc_solve|]. simpl. by iApply wp_value.
    - wp_bind e. iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)".
      destruct pm as [| |vtable m]; [done|done|]. eapply (tac_wp_pure []); [apply pure_thin_wptr|done|tc_solve|]. simpl. by iApply wp_value.
  Qed.

  Lemma wp_px_expr E px n sz (Φ: val → iProp Σ) (l: thin_ptr) :
    px_end px = false → px_ok px → Φ #(l +ₗ (px_len px n * sz)%nat) -∗ WP #l +ₗ px_expr px sz @ E {{ Φ }}.
  Proof.
    iIntros (He Hok) "H". destruct px as [k|p|k]; simpl; [| |done].
    - wp_op. done.
    - destruct Hok as (z & Hev & Hz).
      wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
      wp_op. wp_op. rewrite /= Hev.
      rewrite /int_in_range /= in Hz. rewrite Nat2Z.inj_mul Z2Nat.id; [done|lia].
  Qed.

  Lemma wp_px_cnt E px n (Φ: val → iProp Σ) :
    px_end px = false → px_ok px → Φ #(px_len px n) -∗ WP px_cnt px @ E {{ Φ }}.
  Proof.
    iIntros (He Hok) "H". destruct px as [k|p|k]; simpl; [| |done].
    - by iApply wp_value.
    - destruct Hok as (z & Hev & Hz).
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". rewrite /= Hev.
      rewrite /int_in_range /= in Hz. rewrite Z2Nat.id; [done|lia].
  Qed.

  Lemma wp_usize_op E op (z1 z2 r: Z) (Φ: val → iProp Σ) :
    int_bin_op_eval op usize z1 z2 = Some r → int_in_range usize r →
    Φ #r -∗ WP BinOp (IntOp op usize) #z1 #z2 @ E {{ Φ }}.
  Proof.
    iIntros (Hr Hin) "H". eapply (tac_wp_pure []); [apply (pure_int_op op usize z1 z2 r Hr)|done|tc_solve|].
    simpl. rewrite int_wrap_id //. by iApply wp_value.
  Qed.

  (** The tail offset ([tail_offset_of_align]) at an alignment [a] computed by [ea]: [align_up]. *)
  Lemma wp_tail_offset_of_align E hend ea (a: nat) (Q: iProp Σ) (Φ: val → iProp Σ) :
    (0 < a)%nat → int_in_range usize (hend + a)%nat →
    WP ea @ E {{ w, ⌜w = #a⌝ ∗ Q }} -∗ (Q -∗ Φ #(align_up hend a)) -∗
    WP tail_offset_of_align hend ea @ E {{ Φ }}.
  Proof.
    iIntros (Ha Hr) "WPa H". rewrite /tail_offset_of_align.
    wp_bind ea. iApply (wp_wand with "WPa"). iIntros (?) "[-> Q]". iSpecialize ("H" with "Q").
    iApply wp_let_val; try done. simpl_subst.
    rewrite /int_in_range /= in Hr.
    have Hm := Nat.mod_upper_bound hend a ltac:(lia).
    have Hq : (hend / a ≤ hend)%nat by apply Nat.Div0.div_le_upper_bound; nia.
    wp_bind (BinOp (IntOp IRem usize) (MLit _) _).
    iApply (wp_usize_op _ IRem _ _ (hend `mod` a)%nat).
    { rewrite /= decide_True; [f_equal; rewrite Nat2Z.inj_mod Z.rem_mod_nonneg; lia|].
      rewrite Z.quot_div_nonneg; [|lia|lia]. rewrite -Nat2Z.inj_div /int_in_range /=. lia. }
    { rewrite /int_in_range /=. lia. }
    wp_bind (BinOp (IntOp ISub usize) _ _).
    iApply (wp_usize_op _ ISub _ _ (a - hend `mod` a)%nat).
    { rewrite /= Nat2Z.inj_sub //. lia. }
    { rewrite /int_in_range /=. lia. }
    have Hq' : ((a - hend `mod` a) / a ≤ 1)%nat by apply Nat.Div0.div_le_upper_bound; lia.
    wp_bind (BinOp (IntOp IRem usize) _ _).
    iApply (wp_usize_op _ IRem _ _ ((a - hend `mod` a) `mod` a)%nat).
    { rewrite /= decide_True; [f_equal; rewrite Nat2Z.inj_mod Z.rem_mod_nonneg; lia|].
      rewrite Z.quot_div_nonneg; [|lia|lia]. rewrite -Nat2Z.inj_div /int_in_range /=. lia. }
    { have := Nat.mod_upper_bound (a - hend `mod` a) a ltac:(lia). rewrite /int_in_range /=. lia. }
    iApply (wp_usize_op _ IAdd _ _ (align_up hend a)).
    { rewrite /align_up decide_False; [|lia]. by rewrite /= Nat2Z.inj_add. }
    { have := Nat.mod_upper_bound (a - hend `mod` a) a ltac:(lia).
      rewrite /align_up decide_False; [|lia]. rewrite /int_in_range /=. lia. }
    done.
  Qed.

  (** The tail offset ([tail_offset]) at an alignment [a] computed by [pe_align]: [align_up]. *)
  Lemma wp_tail_offset E hend ls (v: Value) (a: nat) (Φ: val → iProp Σ) :
    (0 < a)%nat → int_in_range usize (hend + a)%nat →
    WP pe_align ls (MLit v) @ E {{ w, ⌜w = #a⌝ }} -∗ Φ #(align_up hend a) -∗
    WP tail_offset hend ls (MLit v) @ E {{ Φ }}.
  Proof.
    iIntros (Ha Hr) "WPa H". iApply (wp_tail_offset_of_align _ _ _ a True%I with "[WPa] [H]"); [done|done| |by iIntros].
    iApply (wp_wand with "WPa"). by iIntros (?) "->".
  Qed.

  Lemma wp_pe_check E e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ w, ⌜v = pe_tupv w⌝ ∗ Φ (MLitV w) }} -∗ WP pe_check e @ E {{ Φ }}.
  Proof.
    iIntros "WP". wp_bind e. iApply (wp_wand with "WP").
    iIntros (v) "(%w & -> & H)". iApply wp_let_val. simpl_subst.
    wp_bind (Proj 1 _). iApply (wp_proj_val _ 1 [w; VBool true]); [done|].
    eapply (tac_wp_pure []); [apply (pure_if true)|done|tc_solve|]. simpl.
    by iApply (wp_proj_val _ 0 [w; VBool true]).
  Qed.

  Lemma pe_deref_body_subst k ols (b: bool) (v: Value) :
    subst "d" (MLit v) (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"]) =
      MkTuple [if b then MLit v else ptr_addr k (MLit v); pe_aligned k ols (MLit v)].
  Proof. by destruct b, k, ols as [[]|]. Qed.

  (** The dereference of the pointer evaluated by [e]: its address ([b = false]) or the pointer
      ([b = true]), and the flag [aligned]. *)
  Lemma wp_pe_deref E k ols (b: bool) e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
      match ols with
      | None => Φ (pe_tupv (if b then ptr_value l pm else VPtr l))
      | Some ls => pe_dok E k ls l pm ∗ Φ (pe_tupv (if b then ptr_value l pm else VPtr l))
      end }} -∗
    WP (let: "d" := e in MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"]) @ E
      {{ Φ }}.
  Proof.
    iIntros "WP".
    have Hc : Closed (BAnon :b: [BNamed "d"] +b+ [])
      (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"]).
    { rewrite /Closed. apply (pe_deref_body_closed []). }
    iApply (wp_bind (fill [LetCtx (BNamed "d")
      (MkTuple [if b then "d" else ptr_addr k "d"; pe_aligned k ols "d"])])).
    iApply (wp_wand with "WP"). iIntros (v) "(%l & %pm & [-> %Hk] & H)". simpl.
    iApply wp_let_val; try done.
    cbn [subst']. rewrite pe_deref_body_subst.
    iAssert (WP pe_aligned k ols (MLit (ptr_value l pm)) @ E {{ v, ⌜v = #true⌝ }} ∗
      Φ (pe_tupv (if b then ptr_value l pm else VPtr l)))%I with "[H]" as "[WPb H]".
    { destruct ols as [ls|]; [done|]. iFrame "H". by iApply wp_value. }
    destruct b.
    - wp_bind (pe_aligned _ _ _). iApply (wp_wand with "WPb"). iIntros (?) "->".
      by iApply (wp_mk_tuple_val _ [_; VBool true]).
    - wp_bind (ptr_addr _ _). iApply wp_ptr_addr. iApply wp_value. iExists l, pm.
      iSplit; [done|].
      wp_bind (pe_aligned _ _ _). iApply (wp_wand with "WPb"). iIntros (?) "->".
      by iApply (wp_mk_tuple_val _ [VPtr l; VBool true]).
  Qed.

  Lemma wp_pe_deref_a E k ols e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
      match ols with None => Φ (pe_tupv (VPtr l)) | Some ls => pe_dok E k ls l pm ∗ Φ (pe_tupv (VPtr l)) end }} -∗
    WP pe_deref_a k ols e @ E {{ Φ }}.
  Proof. apply (wp_pe_deref E k ols false). Qed.

  Lemma wp_pe_deref_p E k ols e (Φ: val → iProp Σ) :
    WP e @ E {{ v, ∃ l pm, ⌜v = MLitV (ptr_value l pm) ∧ pm_kind pm = k⌝ ∗
      match ols with None => Φ (pe_tupv (ptr_value l pm)) | Some ls => pe_dok E k ls l pm ∗ Φ (pe_tupv (ptr_value l pm)) end }} -∗
    WP pe_deref_p k ols e @ E {{ Φ }}.
  Proof. apply (wp_pe_deref E k ols true). Qed.

  (** A projection [e'] of the pointer [Proj 0 "a"] of a place: [e'] is evaluated with the
      evaluation of the place for ["a"]. *)
  Lemma wp_pe_then E e e' (Φ: val → iProp Σ) :
    Closed (BAnon :b: [BNamed "a"] +b+ []) (MkTuple [e'; Proj 1 "a"]) →
    WP e @ E {{ v, ∃ w, ⌜v = pe_tupv w⌝ ∗
      WP subst "a" (MLit (VTuple [w; VBool true])) e' @ E
        {{ u, ∃ w', ⌜u = MLitV w'⌝ ∗ Φ (pe_tupv w') }} }} -∗
    WP pe_then e e' @ E {{ Φ }}.
  Proof.
    iIntros (Hc) "WP". iApply (wp_bind (fill [LetCtx (BNamed "a") (MkTuple [e'; Proj 1 "a"])])).
    iApply (wp_wand with "WP"). iIntros (v) "(%w & -> & H)". simpl.
    iApply wp_let_val; try done.
    rewrite (_: subst' "a" _ (MkTuple [e'; Proj 1 "a"]) =
      MkTuple [subst "a" (MLit (VTuple [w; VBool true])) e'; Proj 1 (MLit (VTuple [w; VBool true]))]);
      [|done].
    wp_bind (subst _ _ e'). iApply (wp_wand with "H"). iIntros (u) "(%w' & -> & H)".
    wp_bind (Proj 1 _). iApply (wp_proj_val _ 1 [w; VBool true]); [done|].
    by iApply (wp_mk_tuple_val _ [w'; VBool true]).
  Qed.

  (** The evaluation of a place whose dereferences meet their obligations: its flag [aligned]
      is [true] (the paths of its slice steps are closed, [pe_wp]). *)
  Lemma wp_pe_place E p :
    (∀ Φ, pe_wp false E p (λ l _, Φ (pe_tupv (VPtr l))) -∗ WP pe_place_a p @ E {{ Φ }}) ∧
    (∀ Φ, pe_wp true E p (λ l pm, Φ (pe_tupv (ptr_value l pm))) -∗ WP pe_place_p p @ E {{ Φ }}).
  Proof.
    induction p as [e|e|k ols q IH|offset k q IH|i q IH|px q IH|px sz q IH|q IH|n q IH|q IH|hend ls q IH|px sz q IH];
      [| |destruct IH as [IHa IHp]..]; split; iIntros (Φ) "H";
      [cbn [pe_wp pe_place_a]|cbn [pe_wp pe_place_p]|cbn [pe_wp pe_place_a]|cbn [pe_wp pe_place_p]
      |destruct (pe_val_dec q) as [[e ->]|Hq]|destruct (pe_val_dec q) as [[e ->]|Hq]
      |cbn [pe_wp pe_place_a pe_place_p]..];
      try iDestruct "H" as (Hpx) "H".
    - iApply (wp_wand with "H"). by iIntros (v) "(%l & %pm & -> & H)".
    - iApply (wp_wand with "H"). by iIntros (v) "(%l & %pm & -> & H)".
    - wp_bind e. iApply (wp_wand with "H"). iIntros (v) "(%l & -> & H)".
      by iApply (wp_mk_tuple_val _ [VPtr l; VBool true]).
    - wp_bind e. iApply (wp_wand with "H"). iIntros (v) "(%l & -> & H)".
      by iApply (wp_mk_tuple_val _ [VPtr l; VBool true]).
    - cbn [pe_wp pe_place_a pe_load]. iApply wp_pe_deref_a. iApply (wp_wand with "H").
      iIntros (v) "(%l & %pm & % & H)". iExists l, pm. iSplit; [done|]. by destruct ols.
    - rewrite pe_wp_deref_nl //. cbn [pe_place_a]. rewrite (pe_load_nl _ _ _ Hq).
      iApply wp_pe_deref_a. wp_bind (pe_check _). iApply wp_pe_check. iApply IHa.
      iApply (pe_wp_mono with "[] H"). iIntros (l _) "H". iExists (VPtr l). iSplit; [done|].
      iApply (wp_wand with "H"). iIntros (v) "(%l' & %pm & % & H)". iExists l', pm.
      iSplit; [done|]. by destruct ols.
    - cbn [pe_wp pe_place_p pe_load]. iApply wp_pe_deref_p. iApply (wp_wand with "H").
      iIntros (v) "(%l & %pm & % & H)". iExists l, pm. iSplit; [done|]. by destruct ols.
    - rewrite pe_wp_deref_nl //. cbn [pe_place_p]. rewrite (pe_load_nl _ _ _ Hq).
      iApply wp_pe_deref_p. wp_bind (pe_check _). iApply wp_pe_check. iApply IHa.
      iApply (pe_wp_mono with "[] H"). iIntros (l _) "H". iExists (VPtr l). iSplit; [done|].
      iApply (wp_wand with "H"). iIntros (v) "(%l' & %pm & % & H)". iExists l', pm.
      iSplit; [done|]. by destruct ols.
    - iApply wp_pe_then; try done. iApply IHa. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "[_ H]". iExists (VPtr l). iSplit; [done|]. simpl_subst.
      wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [VPtr l; VBool true]); [done|]. wp_op.
      rewrite ?bool_decide_true //. iExists (VPtr (l +ₗ offset)). by iFrame.
    - destruct k.
      + iApply wp_pe_then; try done. iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[_ H]". iExists (VPtr l). iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [VPtr l; VBool true]); [done|]. wp_op.
        rewrite ?bool_decide_true //. iExists (VPtr (l +ₗ offset)). by iFrame.
      + iApply wp_pe_then; try done. iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[%Hk H]". have {}Hk := Hk I ltac:(done).
        destruct pm as [|len|]; [done| |done]. iExists _. iSplit; [done|]. rewrite /widen. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_op. wp_pure (UnOp MetaOp _).
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr (l +ₗ offset) (VMLen (Z.of_nat len))). by iFrame.
      + iApply wp_pe_then; try done. iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "[%Hk H]". have {}Hk := Hk I ltac:(done).
        destruct pm as [| |vtable mv]; [done|done|]. iExists _. iSplit; [done|]. rewrite /widen. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_op. wp_pure (UnOp MetaOp _).
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr (l +ₗ offset) (VMVtable vtable)). by iFrame.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "(_ & _ & H)".
    - destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done.
        iApply wp_pe_then; try done. iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite ?bool_decide_true //. simpl.
        iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_pure (UnOp MetaOp _).
        eapply (tac_wp_pure [BinOpRCtx (ConstructWideOp (PTRaw MKLen)) (MLitV (VPtr l))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr l (VMLen (Z.of_nat (n - k)))). by iFrame.
      + have ? := px_cnt_closed px He Hpx.
        iApply wp_pe_then; try done.
        iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & _ & H)". have {}Hok := Hok I.
        set n := match pm with PMLen n => n | _ => 0%nat end.
        iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        wp_bind (px_cnt px). iApply (wp_px_cnt _ _ n); [done|done|].
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr l (VMLen (Z.of_nat (px_len px n)))). by iFrame.
    - destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done.
        iApply wp_pe_then; try done. iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite ?bool_decide_true //. simpl.
        iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_pure (UnOp MetaOp _).
        eapply (tac_wp_pure [BinOpLCtx MultOp #sz; BinOpRCtx OffsetOp (MLitV (VPtr l))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_op. wp_op. rewrite -Nat2Z.inj_mul ?bool_decide_true //. iExists (VPtr (l +ₗ ((n - k) * sz)%nat)). by iFrame.
      + have ? := px_expr_closed px sz He Hpx.
        iApply wp_pe_then; try done.
        iApply IHa. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & _ & H)". iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply (wp_px_expr _ _ (match pm with PMLen n => n | _ => 0%nat end)); [done|done|].
        rewrite ?bool_decide_true //. iExists (VPtr _). by iFrame.
    - destruct (px_end px) eqn:He.
      + destruct px as [| |k]; try done. rewrite /sub_ptr.
        iApply wp_pe_then; try done. iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(_ & %Hn & H)". destruct (Hn I) as (n & -> & Hle & Hr).
        have Hk := px_len_end_le _ _ Hle. rewrite ?bool_decide_true //. simpl.
        iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_pure (UnOp MetaOp _).
        wp_bind (BinOp OffsetOp _ _).
        eapply (tac_wp_pure [BinOpLCtx MultOp #sz; BinOpRCtx OffsetOp (MLitV (VPtr l))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_op. wp_op.
        wp_pure (UnOp MetaOp _).
        wp_pure (UnOp MetaOp _).
        eapply (tac_wp_pure [BinOpRCtx (IntOp ISub usize) (MLitV (VInt (Z.of_nat n))); BinOpRCtx (ConstructWideOp (PTRaw MKLen)) (MLitV (VPtr (l +ₗ Z.of_nat (n - k) * Z.of_nat sz)))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat k)); done|done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        eapply (tac_wp_pure [BinOpRCtx (ConstructWideOp (PTRaw MKLen)) (MLitV (VPtr (l +ₗ Z.of_nat (n - k) * Z.of_nat sz)))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat n - Z.of_nat (n - k))); done
          |done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub; [|lia]. rewrite -Nat2Z.inj_mul.
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr (l +ₗ ((n - k) * sz)%nat) (VMLen (Z.of_nat (n - (n - k))))). by iFrame.
      + have ? := px_expr_closed px sz He Hpx. have ? := px_cnt_closed px He Hpx.
        rewrite /sub_ptr. iApply wp_pe_then; try done.
        iApply IHp. iApply (pe_wp_mono with "[] H").
        iIntros (l pm) "(%Hok & %Hn & H)". destruct (Hn I) as (len & -> & Hle & Hr).
        simpl. iExists _. iSplit; [done|]. simpl_subst.
        wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
        iApply wp_let_val. simpl_subst.
        wp_pure (UnOp ThinPtrOp _).
        wp_bind (BinOp OffsetOp _ _).
        iApply (wp_px_expr _ _ len); [done|done|].
        wp_pure (UnOp MetaOp _).
        wp_bind (px_cnt px). iApply (wp_px_cnt _ _ len); [done|done|].
        eapply (tac_wp_pure [BinOpRCtx (ConstructWideOp (PTRaw MKLen)) (MLitV (VPtr (l +ₗ (px_len px len * sz)%nat)))]);
          [apply (pure_int_op ISub usize _ _ (Z.of_nat len - Z.of_nat (px_len px len))); done
          |done|tc_solve|]. simpl.
        rewrite int_wrap_id; [|rewrite /int_in_range /= in Hr |- *; lia].
        rewrite -Nat2Z.inj_sub //.
        wp_pure (BinOp (ConstructWideOp _) _ _).
        rewrite ?bool_decide_true //. iExists (VWPtr (l +ₗ (px_len px len * sz)%nat) (VMLen (Z.of_nat (len - px_len px len)))). by iFrame.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply wp_pe_then; try done. iApply IHa. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "H". iExists _. iSplit; [done|]. simpl_subst.
      wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
      wp_pure (BinOp (ConstructWideOp _) _ _).
      rewrite ?bool_decide_true //. iExists (VWPtr l (VMLen (Z.of_nat n))). by iFrame.
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply IHa. iApply (pe_wp_mono with "[] H"). by iIntros (l pm) "H".
    - iApply wp_pe_then; [rewrite /Closed /= ?andb_True; split_and?; try done; try set_solver;
        first [apply tail_offset_closed|apply pe_align_closed]; set_solver|].
      iApply IHp. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "(%Hk & %a & [%Ha %Hr] & Tok & H)".
      destruct pm as [| |vtable mv]; [done|done|]. iExists _. iSplit; [done|].
      rewrite (_: subst "a" _ _ = (let: "f" := Proj 0 (MLit (VTuple [VWPtr l (VMVtable vtable); VBool true])) in
        UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f")%E); [|by destruct ls].
      have Hc : Closed (BAnon :b: [BNamed "f"] +b+ []) (UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f")%E
        by rewrite /Closed /= ?andb_True; split_and?; try done; try set_solver;
        first [apply tail_offset_closed|apply pe_align_closed]; set_solver.
      iApply (wp_bind (fill [LetCtx (BNamed "f") (UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f")%E])).
      iApply (wp_proj_val _ 0 [_; VBool true]); [done|]. simpl.
      iApply wp_let_val.
      rewrite (_: subst' "f" _ _ = (UnOp ThinPtrOp (MLit (VWPtr l (VMVtable vtable))) +ₗ
        tail_offset hend ls (MLit (VWPtr l (VMVtable vtable))))%E); [|by destruct ls].
      wp_pure (UnOp ThinPtrOp _). wp_bind (tail_offset _ _ _).
      iApply (wp_tail_offset with "Tok"); [done|done|]. wp_op.
      rewrite ?bool_decide_true //. iExists (VPtr (l +ₗ align_up hend a)). by iFrame.
    - iApply wp_pe_then; [rewrite /Closed /widen /= ?andb_True; split_and?; try done; try set_solver;
        first [apply tail_offset_closed|apply pe_align_closed]; set_solver|].
      iApply IHp. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "(%Hk & %a & [%Ha %Hr] & Tok & H)".
      destruct pm as [| |vtable mv]; [done|done|]. iExists _. iSplit; [done|].
      rewrite (_: subst "a" _ _ = widen MKVtable (Proj 0 (MLit (VTuple [VWPtr l (VMVtable vtable); VBool true])))
        (tail_offset hend ls "f")); [|by destruct ls].
      rewrite /widen.
      have Hc : Closed (BAnon :b: [BNamed "f"] +b+ []) (BinOp (ConstructWideOp (PTRaw MKVtable))
        (UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f") (UnOp MetaOp "f"))%E
        by rewrite /Closed /= ?andb_True; split_and?; try done; try set_solver;
        first [apply tail_offset_closed|apply pe_align_closed]; set_solver.
      iApply (wp_bind (fill [LetCtx (BNamed "f") (BinOp (ConstructWideOp (PTRaw MKVtable))
        (UnOp ThinPtrOp "f" +ₗ tail_offset hend ls "f") (UnOp MetaOp "f"))%E])).
      iApply (wp_proj_val _ 0 [_; VBool true]); [done|]. simpl.
      iApply wp_let_val.
      rewrite (_: subst' "f" _ _ = (BinOp (ConstructWideOp (PTRaw MKVtable))
        (UnOp ThinPtrOp (MLit (VWPtr l (VMVtable vtable))) +ₗ tail_offset hend ls (MLit (VWPtr l (VMVtable vtable))))
        (UnOp MetaOp (MLit (VWPtr l (VMVtable vtable)))))%E); [|by destruct ls].
      wp_pure (UnOp ThinPtrOp _). wp_bind (tail_offset _ _ _).
      iApply (wp_tail_offset with "Tok"); [done|done|]. wp_op. wp_pure (UnOp MetaOp _).
      wp_pure (BinOp (ConstructWideOp _) _ _).
      rewrite ?bool_decide_true //. iExists (VWPtr (l +ₗ align_up hend a) (VMVtable vtable)). by iFrame.
    - destruct Hpx as [Hpx He]. rewrite He. have ? := px_expr_closed px sz He Hpx.
      have ? := px_cnt_closed px He Hpx.
      iApply wp_pe_then; [by apply index_ptr_then_closed|]. iApply IHp. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "(%Hok & %Hn & H)". destruct Hn as (n & -> & Hlt).
      iExists _. iSplit; [done|]. rewrite /index_ptr. simpl_subst.
      wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
      iApply wp_let_val. simpl_subst.
      wp_bind (px_cnt px). iApply (wp_px_cnt _ _ n); [done|done|].
      wp_pure (UnOp MetaOp _). wp_op.
      rewrite bool_decide_true; [|rewrite (px_len_nend px n 0 He); lia].
      wp_pure (If _ _ _). wp_pure (UnOp ThinPtrOp _).
      iApply (wp_px_expr _ _ 0); [done|done|].
      rewrite ?bool_decide_true //. iExists (VPtr _). by iFrame.
    - destruct Hpx as [Hpx He]. rewrite He. have ? := px_expr_closed px sz He Hpx.
      have ? := px_cnt_closed px He Hpx.
      iApply wp_pe_then; [by apply index_ptr_then_closed|]. iApply IHp. iApply (pe_wp_mono with "[] H").
      iIntros (l pm) "(%Hok & %Hn & H)". destruct Hn as (n & -> & Hlt).
      iExists _. iSplit; [done|]. rewrite /index_ptr. simpl_subst.
      wp_bind (Proj 0 _). iApply (wp_proj_val _ 0 [_; VBool true]); [done|].
      iApply wp_let_val. simpl_subst.
      wp_bind (px_cnt px). iApply (wp_px_cnt _ _ n); [done|done|].
      wp_pure (UnOp MetaOp _). wp_op.
      rewrite bool_decide_true; [|rewrite (px_len_nend px n 0 He); lia].
      wp_pure (If _ _ _). wp_pure (UnOp ThinPtrOp _).
      iApply (wp_px_expr _ _ 0); [done|done|].
      rewrite ?bool_decide_true //. iExists (VPtr _). by iFrame.
  Qed.

  Lemma wp_pe_addr E p Φ : pe_wp false E p (λ l _, Φ #l) -∗ WP pe_addr p @ E {{ Φ }}.
  Proof.
    iIntros "H". iApply wp_pe_check. iApply (proj1 (wp_pe_place E p)).
    iApply (pe_wp_mono with "[] H"). iIntros (l _) "H". iExists (VPtr l). by iFrame.
  Qed.

  Lemma wp_pe_ptr E p Φ :
    pe_wp true E p (λ l pm, Φ (MLitV (ptr_value l pm))) -∗ WP pe_ptr p @ E {{ Φ }}.
  Proof.
    iIntros "H". rewrite /pe_ptr. wp_bind (pe_place_p p). iApply (proj2 (wp_pe_place E p)).
    iApply (pe_wp_mono with "[] H"). iIntros (l pm) "H".
    by iApply (wp_proj_val _ 0 [_; VBool true]).
  Qed.

  (** The evaluation of a place for an access or an [AddrOf] ([t = false], [pe_prog b]), or to
      the pair of its address ([b = false]) or its pointer and its flag [aligned] ([t = true]:
      a place that is continued by further steps, e.g. a projection), and its result for the
      location [l] and the metadata [pm]. *)
  Definition pe_eval (t b: bool) (p: place_expr) : expr :=
    if t then (if b then pe_place_p p else pe_place_a p) else pe_prog b p.

  Definition pe_tres (t b: bool) (l: thin_ptr) (pm: ptr_meta) : val :=
    if t then pe_tupv (if b then ptr_value l pm else VPtr l)
    else if b then MLitV (ptr_value l pm) else #l.

  Lemma pe_tres_thin t b l : pe_tres t b l PMThin = pe_tres t false l PMThin.
  Proof. by destruct t, b. Qed.

  Lemma wp_pe_eval (t b: bool) E p Φ :
    pe_wp b E p (λ l pm, Φ (pe_tres t b l pm)) -∗ WP pe_eval t b p @ E {{ Φ }}.
  Proof.
    iIntros "H". destruct t, b; rewrite /pe_eval /pe_prog.
    - by iApply (proj2 (wp_pe_place E p)).
    - by iApply (proj1 (wp_pe_place E p)).
    - by iApply wp_pe_ptr.
    - by iApply wp_pe_addr.
  Qed.

  (** A thin place: its pointer is its address. *)
  Lemma wp_pe_eval_thin (t b: bool) E p Φ :
    (b → pe_kind p = MKThin) →
    pe_wp false E p (λ l _, Φ (pe_tres t false l PMThin)) -∗ WP pe_eval t b p @ E {{ Φ }}.
  Proof.
    iIntros (Hb) "H". iApply wp_pe_eval. destruct b; [|iApply (pe_wp_mono with "[] H"); by iIntros (l pm) "H"].
    assert ((∃ e, p = PELocal e) ∨ ∀ e, p ≠ PELocal e) as [[e ->]|Hl]
      by (destruct p; [left; by eexists|right; done..]).
    - cbn [pe_wp]. iApply (wp_wand with "H"). iIntros (v) "(%l & %pm & -> & H)".
      iExists l, PMThin. iSplit; [done|]. by rewrite pe_tres_thin.
    - iDestruct (pe_wp_thin false true with "H") as "H"; [by apply Hb|done|].
      iApply (pe_wp_mono with "[] H"). iIntros (l pm) "[-> H]". by rewrite pe_tres_thin.
  Qed.
End pe_wp.
