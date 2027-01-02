(** * Accessing the hole of a place context below unique borrows

  A place context may contain [PUniq κ K] steps: the hole is in the referent of a unique
  borrow, inside the node of [UniqLty]. Across such a step the ownership of the plugged
  place does not split as a separating conjunction (it splits only along an owned path,
  [PctxOwnedPath]): the referent is held by the borrow at [κ] (a compound place [cpd_own], or
  a leaf [uniq_body]), which has to be opened. This file gives the generalized split, an
  _access_ to the hole of any context ([pctx_gacc]), from the [Owned m] interpretation of the
  plugged place (the root of an owned place is in [Owned 1] mode, see [place_own.v]), at the
  flag [o] of the interpretation ([ltype_own_ogcp]; [o = true] in the bodies of unique
  borrows), with a guard of the lifetime [pctx_olft K o]:

  - the hole is in the mode [pctx_kind K (Owned m) x]: [Owned] with the number of owned
    pointers since the last [PUniq] (or since the root), or [Uniq κ ξi] if the context ends
    with [PUniq κ PHole] (the hole is the whole referent of the innermost borrow);
  - the enclosing borrows are opened one after the other ([cpd_rebody_gen], each with half
    of the remaining lifetime token), their lazy contents are run, and the laters in front
    of the nodes of [UniqLty] are stripped with later credits (a number bounded by the
    depth of the place, [pctx_gacc_stmt]); outside the bodies of unique borrows
    ([o = false]), the node of the outermost unique borrow holds the outer tokens of the
    opened nodes of its body ([utok]): those of the frame of the path keep the lifetimes of
    the opened nodes alive during the access, those of the hole go with the hole
    ([pctx_acc_ubody]);
  - the pointer cells on the path ([pctx_ptrs]) are handed out, so that the address of the hole can be
    computed ([wp_pctx_vbptrs], one load per owned pointer or unique borrow, as [pctx_expr]);
  - the closer ([pctx_gcloser]) takes a new hole (of the same folded type and size, so the
    core may change: the bodies are switched with [cpd_rebody_gen]), whose blocked lifetimes
    are included in all enclosing borrow lifetimes ([pctx_ulfts]), and whose refinement may
    depend on new prophecy variables [ζl']: their tokens are passed through the closers of
    all enclosing borrows (each extends its reservation), from the outermost to the
    innermost, to a view shift that produces the new hole. The root may get larger depths.
    The blocked lifetimes of the new hole need not be included in the enclosing borrow
    lifetimes if they are among those of the old hole and the lifetimes kept alive by its
    opened nodes are among those of the old hole ([pat_okeys]; e.g. when the hole is only
    read, or unblocked), or as in [pat_mix].

  See [design_docs/verus-belt-phase3-design.md], section "PUniq". *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath lty_wf bown_obs.
From lrust.typing Require Import uniq_util uniq_bor own shr_bor bytes_layout value_ctx freeable_util struct bmask_plug pctx_tree pctx_retype tstruct_ty.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".


Implicit Type 𝔄 𝔅: syn_type.

(** [PctxUExcl] of the context below a step, from that of the step. *)
Ltac uexcl_step := rewrite /PctxUExcl; cbn [pctx_uexcl]; let H := fresh in intros H;
  first [exact H|by apply andb_True in H as [_ ?]].


(** * The places that own their bytes *)

Section lty_forget.
  Context `{!typeG Σ}.

  (** The type of a place is sized. *)
  Definition lty_sized {𝔄} (lt: lty 𝔄) : bool := syn_sized 𝔄.

  (** [lty_forget lt]: the bytes of the place are owned (outside the pointees of its
      pointers): no blocked or shared-blocked leaf; the fields of the
      structs (without an unsized tail), the payloads of the sums and the valid fields of the
      unfolded unions are sized. Slice places are not supported. *)
  Fixpoint lty_forget {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | OfTy _ | Moved _ | OfRes _ | ShrLty _ _ | UniqLty _ _ | ResUniqLty _ _ | OwnPtrLty _ _
    | MaybeMoved _ _ => True
    | GStructLty _ u lts => u = false ∧
        (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
          match lts with
          | +[] => True
          | lt' +:: lts' => lty_sized lt' ∧ lty_forget lt' ∧ go lts'
          end) _ lts
    | SumLty _ _ _ lt' => lty_sized lt' ∧ lty_forget lt'
    (* An unfolded union: every valid field. *)
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt' => lty_sized lt' ∧ lty_forget lt' | None => True end) lts)
    | OpenedLty lt' _ _ _ => lty_forget lt'
    (* An enum at any variant: every component. *)
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt', lty_sized lt' ∧ lty_forget lt') lts)
    | _ => False
    end.

  Fixpoint ltys_forget {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
    match lts with
    | +[] => True
    | lt' +:: lts' => lty_sized lt' ∧ lty_forget lt' ∧ ltys_forget lts'
    end.

  Lemma lty_forget_struct {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_forget (GStructLty L u lts) ↔ u = false ∧ ltys_forget lts.
  Proof.
    cbn [lty_forget]. f_equiv. induction lts as [|𝔅 𝔅l lt lts IH]; [done|]. simpl. by rewrite IH.
  Qed.

  Lemma lty_forget_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) :
    lty_forget (UnionLty UL tyl lts) ↔ ∀ j lt, lts +!! j = Some lt → lty_sized lt ∧ lty_forget lt.
  Proof.
    cbn [lty_forget]. rewrite foldr_and_hcmap HForall_hlookup_iff. split.
    - intros H j lt Hj. have := H j. by rewrite Hj.
    - intros H j. destruct (lts +!! j) as [lt|] eqn:Hj; [by apply H|done].
  Qed.

  Lemma lty_forget_sumany {𝔄l} EL (lts: hlist lty 𝔄l) :
    lty_forget (SumAnyLty EL lts) ↔ ∀ j, lty_sized (lts +!! j) ∧ lty_forget (lts +!! j).
  Proof. cbn [lty_forget]. by rewrite foldr_and_hcmap HForall_hlookup_iff. Qed.

  (** A place that owns its bytes has no exclusive bytes. *)
  Lemma slty_excl_forget {𝔄} (lt: lty 𝔄) : lty_forget lt → ∀ m, slty_excl m lt = [].
  Proof.
    induction 𝔄, lt as [𝔄 ty|𝔄 ty α|𝔄 lt κ' IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|𝔄 lt κ' IH|𝔄 ty|𝔄 lt κ' IH|𝔄 ty|𝔄 ty0|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty0 lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros Hf mx; try done.
    - apply lty_forget_struct in Hf as [-> Hf]. cbn [slty_excl].
      apply concat_nil_Forall. revert Hf. generalize (struct_goffsets L false 𝔄l PMThin).
      induction IH as [|𝔅 𝔅l lt lts IHh IHt IH']; intros offsets Hf; [by destruct offsets|].
      destruct Hf as (_ & Hl & Hf). destruct offsets as [|o offsets]; [constructor|]. cbn [zip_with hcmap]. constructor.
      + by rewrite IHh.
      + by apply IH'.
    - destruct Hf as [_ Hf]. cbn [slty_excl]. by rewrite IH.
    - cbn [slty_excl]. rewrite /union_excl. apply concat_nil_Forall.
      have {}Hf := proj1 (lty_forget_union UL tyl ults) Hf. apply Forall_lookup=> k ks Hk.
      rewrite list_lookup_imap in Hk. apply fmap_Some_1 in Hk as (ks' & Hk' & ->).
      apply hcmap_lookup_inv in Hk' as (j & <- & ->).
      destruct (ults +!! j) as [lt|] eqn:Hj; [|done].
      have Hu := HForall_hlookup _ _ j IHu. rewrite Hj in Hu.
      destruct (Hf j lt Hj) as [_ Hfl]. by rewrite (Hu lt eq_refl Hfl).
    - by apply IHo.
    - have {}Hf := proj1 (lty_forget_sumany _ _) Hf. cbn [slty_excl]. apply concat_nil_Forall, Forall_lookup=> k ks Hk.
      rewrite list_lookup_imap in Hk. apply fmap_Some_1 in Hk as (ks' & Hk' & ->).
      apply hcmap_lookup_inv in Hk' as (j & <- & ->).
      rewrite (HForall_hlookup _ _ j IHs) //. apply Hf.
  Qed.

  Lemma lty_excl_forget {𝔄} (lt: lty 𝔄) : lty_forget lt → lty_excl lt = [].
  Proof. intros Hf. by apply slty_excl_forget. Qed.

  Lemma lty_xexcl_forget {𝔄} (lt: lty 𝔄) : lty_forget lt → lty_xexcl lt = λ _, [].
  Proof. intros Hf. apply functional_extensionality=> mx. by apply slty_excl_forget. Qed.

  Lemma slty_vexcl_forget {𝔄} (lt: lty 𝔄) m r : lty_forget lt → slty_vexcl m lt r = [].
  Proof. intros Hf. apply slty_vexcl_nil. by apply slty_excl_forget. Qed.

  Lemma lty_vxexcl_forget {𝔄} (lt: lty 𝔄) r : lty_forget lt → lty_vxexcl lt r = λ _, [].
  Proof. intros Hf. apply functional_extensionality=> mx. by apply slty_vexcl_forget. Qed.
End lty_forget.

(** * Patterns without blocked leaves *)

Fixpoint pat_tok (p: lpat) : bool :=
  match p with
  | PatLeaf | PatUniq _ | PatOwn _ => true
  | PatUniqBlocked _ | PatShrBlocked _ _ => false
  | PatStruct ps => (fix go (ps: list lpat) : bool :=
      match ps with [] => true | p :: ps => pat_tok p && go ps end) ps
  | PatSum p | PatOpened _ _ p => pat_tok p
  end.

Lemma pat_tok_struct ps : pat_tok (PatStruct ps) ↔ Forall (λ p, pat_tok p) ps.
Proof.
  cbn [pat_tok]. induction ps as [|p ps IH]; [split; [constructor|done]|].
  rewrite Forall_cons -IH. destruct (pat_tok p); simpl; tauto.
Qed.

Lemma pat_tok_pat_struct p : pat_tok p → Forall (λ p, pat_tok p) (pat_struct p).
Proof. destruct p; simpl; try (by constructor). by rewrite -pat_tok_struct. Qed.

Lemma pat_tok_nth p j : pat_tok p → pat_tok (pat_nth p j).
Proof.
  intros Hp. rewrite /pat_nth. destruct (pat_struct p !! j) as [p'|] eqn:Hj; [|done].
  exact (Forall_lookup_1 _ _ _ _ (pat_tok_pat_struct p Hp) Hj).
Qed.

Lemma pat_tok_sum p : pat_tok p → pat_tok (pat_sum p).
Proof. by destruct p. Qed.

Section lty_xleaf.
  Context `{!typeG Σ}.

  (** The exclusive leaves (at their patterns): their bytes do not depend on the backend. *)
  Definition lty_xleaf {𝔄} (lt: lty 𝔄) (p: lpat) : Prop :=
    match lt with
    | UniqBlocked _ α => p = PatUniqBlocked α
    | DropBlocked _ _ => True
    | _ => False
    end.

  Lemma ltype_obownb_xleaf {iv: bool} {o 𝔄} bk bk' (lt: lty 𝔄) m p r tπ d g tid l :
    lty_xleaf lt p →
    ltype_obownb bk o false false iv lt m p r tπ d g tid l ⊣⊢
    ltype_obownb bk' o false false iv lt m p r tπ d g tid l.
  Proof. destruct lt; simpl; try done; intros ->; done. Qed.

  (** An exclusive leaf that is not at a fat position is sized. *)
  Lemma ltype_obownb_xleaf_sized {iv: bool} {o 𝔄} bk (lt: lty 𝔄) m p r tπ d g tid l :
    lty_xleaf lt p →
    ltype_obownb bk o false false iv lt m p r tπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    destruct lt; simpl; try done; [intros ->..|intros _].
    - iIntros "(%bπ & _ & L)". destruct r as [lr|]; [|done]. by iDestruct "L" as "(_ & [_ %] & _)".
    - destruct r as [lr|]; [|by iIntros "[]"]. by iIntros "(%fbs & _ & _ & _ & _ & %)".
  Qed.

  Lemma lty_excl_xleaf {𝔄} (lt: lty 𝔄) p : lty_xleaf lt p → lty_excl lt = seq 0 (syn_bsize 𝔄).
  Proof. by destruct lt. Qed.

  Lemma lty_xexcl_xleaf {𝔄} (lt: lty 𝔄) p : lty_xleaf lt p → lty_xexcl lt = λ _, seq 0 (syn_bsize 𝔄).
  Proof. by destruct lt. Qed.

  Lemma lty_vxexcl_xleaf {𝔄} (lt: lty 𝔄) p r : lty_xleaf lt p → lty_vxexcl lt r = λ _, seq 0 (syn_bsize 𝔄).
  Proof. by destruct lt. Qed.
End lty_xleaf.

(** * Functions on contexts *)

Section pctx_fun.
  Context `{!typeG Σ}.

  Definition kind_laters (k: bor_kind) : nat := match k with Owned m => m | Uniq _ _ => 0 end.

  (** The mode of the hole, from a root of mode [k] and value [x]. Inside a unique borrow the
      node is in [Owned 0] mode, so the number of laters restarts after a [PUniq]. *)
  Fixpoint pctx_kind {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bor_kind → ~~𝔄 → bor_kind :=
    match K in pctx 𝔅 𝔄 return bor_kind → ~~𝔄 → bor_kind with
    | PHole => λ k _, k
    | GPField _ _ _ K _ => λ k x, pctx_kind K (Owned (kind_laters k)) (phd (psepr x))
    | GPOwn _ _ K => λ k x, pctx_kind K (Owned (kind_laters k + 1)) x.2
    | PSum _ _ i w K => λ k x, pctx_kind K (Owned (kind_laters k)) (psum_proj_or i x w)
    | PUnionF _ _ _ i w K => λ k x, pctx_kind K (Owned (kind_laters k)) (union_get i x w)
    | PUniq κ K => λ _ x, pctx_kind K (Uniq κ (uniq_bor_ξi x)) (uniq_bor_current x)
    (* Only meaningful below no shared reference ([PctxNoShr]); as [POwn]. *)
    | PShr _ K => λ k x, pctx_kind K (Owned (kind_laters k + 1)) x.2
    (* Only meaningful below no resolved unique borrow ([PctxNoShr]); as [POwn]. *)
    | PResUniq _ K => λ k x, pctx_kind K (Owned (kind_laters k + 1)) (uniq_bor_current x)
    (* Slice places: as [PField]. *)
    | PConcatL K _ px => λ k xs, pctx_kind K (Owned (kind_laters k)) (take (px_len px (length xs)) xs)
    | PConcatR _ K px => λ k xs, pctx_kind K (Owned (kind_laters k)) (drop (px_len px (length xs)) xs)
    | PElem w K => λ k xs, pctx_kind K (Owned (kind_laters k)) (hd w xs)
    | PSliceAt _ px w K => λ k xs, pctx_kind K (Owned (kind_laters k)) (nth (px_len px 0) xs w)
    | PAsSlice _ _ K => λ k xs, pctx_kind K (Owned (kind_laters k)) (array_to_list xs)
    | PAsArray n _ w K => λ k xs, pctx_kind K (Owned (kind_laters k)) (parray_set n w xs)
    (* The contents of an opened node are in [Owned] mode. *)
    | POpened _ _ _ K => λ k x, pctx_kind K (Owned (kind_laters k)) x
    end.

  (** The lifetimes of the enclosing unique borrows, outermost first. *)
  Fixpoint pctx_ulfts {𝔅 𝔄} (K: pctx 𝔅 𝔄) : list lft :=
    match K with
    | PHole => []
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_ulfts K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_ulfts K
    | PUniq κ K => κ :: pctx_ulfts K
    end.

  (** The lifetime of the shared view of the hole of [K], below a shared reference (or a
      resolved unique borrow) at [κ]: a unique borrow at [κ'] gives [κ ⊓ κ'] (its sharing
      predicate), a shared reference at [κ'] gives [κ'] (its ownership predicate is
      persistent). *)
  Fixpoint pctx_slft {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
    match K with
    | PHole => κ
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_slft K κ
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_slft K κ
    | PUniq κ' K | PResUniq κ' K => pctx_slft K (κ ⊓ κ')
    | PShr κ' K => pctx_slft K κ'
    end.

  (** The lifetimes that must be alive to access the hole of [K] (to read, write, share or
      borrow it, and to convert it), below lifetimes [κ] that must be alive above [K]: their
      intersection. Each unique borrow, shared reference and resolved unique borrow on the
      path adds its lifetime (below a shared reference or a resolved unique borrow: the
      guarded loads of the pointers of the view). An opened node ([POpened]) drops the
      lifetimes above it: the outer tokens of the opened node, held by the outermost unique
      borrow node, keep them alive ([pctx_olft]); an opened node is never below a shared
      reference or a resolved unique borrow ([pctx_vin_no_opened]). No lifetime of a type: at
      the whole referent of a unique borrow at [κ], the access gives
      [κ ⊑ ty_lft (lty_fold lt)] ([pctx_uincl]). *)
  Fixpoint pctx_lft' {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κ: lft) : lft :=
    match K with
    | PHole => κ
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K
    | PAsArray _ _ _ K => pctx_lft' K κ
    | POpened _ _ _ K => pctx_lft' K static
    | PUniq κ' K | PShr κ' K | PResUniq κ' K => pctx_lft' K (κ ⊓ κ')
    end.

  (** The lifetimes that must be alive to access the hole of [K] ([pctx_lft']; [static] for an
      owned path). *)
  Definition pctx_lft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
    pctx_lft' K static.

  (** The lifetime of the view of the hole at the first shared reference or resolved unique
      borrow on the path, if any. *)
  Fixpoint pctx_vlft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
    match K with
    | PHole => None
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K => pctx_vlft K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_vlft K
    | PShr κ K | PResUniq κ K => Some (pctx_slft K κ)
    end.

  (** The bound of the lifetime of a borrow of the hole of [K]: the lifetime of the view of
      the hole below the first shared reference or resolved unique borrow, if any
      ([pctx_vlft]; the unique borrows above it do not matter, e.g. [&**x: &'b T] for
      [x: &'a mut &'b T]); otherwise the intersection of the enclosing unique borrow
      lifetimes ([static] for an owned path). *)
  Fixpoint pctx_blft {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lft :=
    match K with
    | PHole => static
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_blft K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_blft K
    | PUniq κ K => match pctx_vlft K with Some β => β | None => κ ⊓ pctx_blft K end
    | PShr κ K | PResUniq κ K => pctx_slft K κ
    end.

  (** The lifetime [κo] kept alive by the first opened node ([POpened]) on the path, also below
      unique borrows, if any (below no shared reference and no resolved unique borrow). *)
  Fixpoint pctx_fopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
    match K with
    | PHole => None
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K => pctx_fopen K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_fopen K
    | POpened _ κo _ _ => Some κo
    | PShr _ _ | PResUniq _ _ => None
    end.

  (** The lifetime that must be alive to access the hole of [K] ([pctx_gacc_stmt]), at the
      flag [o] of the interpretation ([ltype_own_ogcp]): as [pctx_blft], but a unique borrow
      at [κ] above the first opened node [POpened] with lifetime [κo] below it needs [κo] at
      [o = true] (its body; [κo ⊑ κ], [oincl]) and nothing at [o = false] (the outer tokens of
      the opened node, held by the outermost unique borrow node, keep [κo] alive). Below a
      unique borrow, the access is at [o = true]. *)
  Fixpoint pctx_olft {𝔅 𝔄} (K: pctx 𝔅 𝔄) (o: bool) : lft :=
    match K with
    | PHole => static
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_olft K o
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_olft K o
    | PUniq κ K => match pctx_vlft K with
        | Some β => β
        | None => (match pctx_fopen K with Some κo => if o then κo else static | None => κ end) ⊓
            pctx_olft K o
        end
    | PShr κ K | PResUniq κ K => pctx_slft K κ
    end.

  (** The number of owned pointers and unique borrows on the path (the depth decreases by
      at least one at each). *)
  Fixpoint pctx_dlev {𝔅 𝔄} (K: pctx 𝔅 𝔄) : nat :=
    match K with
    | PHole => 0
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_dlev K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_dlev K
    | GPOwn _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => S (pctx_dlev K)
    end.

  (** The later credits for an access ([pctx_acc]), at a depth [d] and with [m] laters:
      none below no unique borrow; otherwise the [m] laters and one per pointer on the path
      (an owned pointer adds a later to strip at the next unique borrow, which also takes one
      for its lazy contents), at most [d]. *)
  Definition pctx_acc_cred {𝔅 𝔄} (K: pctx 𝔅 𝔄) (m d: nat) : nat :=
    match pctx_ulfts K with [] => 0 | _ => m + d end.

  Lemma pctx_acc_cred_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) m d : pctx_acc_cred K m d ≤ m + d.
  Proof. rewrite /pctx_acc_cred. destruct (pctx_ulfts K); lia. Qed.

  (** The context ends with [PUniq κ PHole] (the hole is the whole referent of the
      innermost unique borrow, in [Uniq] mode). *)
  Fixpoint pctx_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : option lft :=
    match K with
    | PHole => None
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PShr _ K | PResUniq _ K => pctx_uend K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_uend K
    | PUniq κ K => match K with PHole => Some κ | _ => pctx_uend K end
    end.

  (** The lifetimes a conversion of the hole of [K] at [lt] gets (below no shared reference and
      no resolved unique borrow): [pctx_lft K] and, at the whole referent of a unique borrow
      ([pctx_uend]), the lifetime of the folded type of the hole (its guarded update is run in
      [Uniq] mode). *)
  Definition pctx_ulft {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) : lft :=
    pctx_lft K ⊓ match pctx_uend K with Some _ => ty_lft (lty_fold lt) | None => static end.

  (** The whole referent of a unique borrow is at an invalid position ([pctx_hinv]). *)
  Lemma pctx_uend_hinv {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ b : pctx_uend K = Some κ → pctx_hinv K b = false.
  Proof.
    induction K in b |- *; simpl; try done; try (by apply IHK).
    destruct K; simpl; try done; intros H; by apply (IHK false).
  Qed.

  (** The number of laters of the hole, if it is in [Owned] mode. *)
  Fixpoint pctx_hmode {𝔅 𝔄} (K: pctx 𝔅 𝔄) (m: nat) : nat :=
    match K with
    | PHole => m
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K => pctx_hmode K m
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K => pctx_hmode K m
    | GPOwn _ _ K | PShr _ K | PResUniq _ K => pctx_hmode K (m + 1)
    | PUniq _ K => pctx_hmode K 0
    end.

  (** The prophecy id of the innermost unique borrow, if the hole is its whole referent. *)
  Fixpoint pctx_hξi {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → positive :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → positive with
    | PHole => λ _, 1%positive
    | GPField _ _ _ K _ => λ x, pctx_hξi K (phd (psepr x))
    | GPOwn _ _ K | PShr _ K => λ x, pctx_hξi K x.2
    | PResUniq _ K => λ x, pctx_hξi K (uniq_bor_current x)
    | PSum _ _ i w K => λ x, pctx_hξi K (psum_proj_or i x w)
    | PUnionF _ _ _ i w K => λ x, pctx_hξi K (union_get i x w)
    | PConcatL K _ px => λ xs, pctx_hξi K (take (px_len px (length xs)) xs)
    | PConcatR _ K px => λ xs, pctx_hξi K (drop (px_len px (length xs)) xs)
    | PElem w K => λ xs, pctx_hξi K (hd w xs)
    | PSliceAt _ px w K => λ xs, pctx_hξi K (nth (px_len px 0) xs w)
    | PAsSlice _ _ K => λ xs, pctx_hξi K (array_to_list xs)
    | PAsArray n _ w K => λ xs, pctx_hξi K (parray_set n w xs)
    | POpened _ _ _ K => pctx_hξi K
    | PUniq _ K => λ x, match K with
        | PHole => uniq_bor_ξi x
        | _ => pctx_hξi K (uniq_bor_current x)
        end
    end.

  (** A pointer cell at some backend (in memory, or in the storage of an unfolded union). *)
  Definition ptr_bkcell (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) : iProp Σ :=
    ∃ bk bs, bk_wf bk ∗ ptr_vcell_atb bk l l' pm bs.

  Lemma ptr_bkcell_valid l l' pm : ptr_bkcell l l' pm -∗ ⌜ptr_valid l' ∧ pm_valid pm⌝.
  Proof.
    iIntros "(%bk & %bs & _ & C)". rewrite ptr_vcell_atb_eq. iDestruct "C" as "(_ & %H & _)".
    iPureIntro. by eapply ptr_vbytes_valid.
  Qed.

  Lemma oroot_ok_pm_valid {𝔄} l (x: ~~𝔄) : oroot_ok l x → pm_valid (syn_pmeta x).
  Proof.
    rewrite oroot_ok_m /oroot_okm. intros (_ & [Hs|(_ & ? & _)] & _); [|done].
    by rewrite syn_pmeta_sized.
  Qed.

  Lemma ptr_vcell_atb_valid bk l l' pm bs : ptr_vcell_atb bk l l' pm bs -∗ ⌜ptr_valid l' ∧ pm_valid pm⌝.
  Proof.
    iIntros "C". rewrite ptr_vcell_atb_eq. iDestruct "C" as "(_ & %H & _)".
    iPureIntro. by eapply ptr_vbytes_valid.
  Qed.

  (** The pointer cells on the path. *)
  Fixpoint pctx_ptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → thin_ptr → iProp Σ :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr → iProp Σ with
    | PHole => λ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x l,
        pctx_ptrs K n (phd (psepr x)) (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))
    (* The cell of an owned pointer, a unique borrow, a shared reference or a resolved unique
       borrow is a pointer of the metadata of its referent ([own_node], [uniq_node]), whose
       addresses are valid at the size of the value of the referent; the referent has the
       alignment and the vtables of its metadata ([vptr_ok]). *)
    | GPOwn _ _ K => λ x l, ptr_bkcell l x.1.1 (syn_pmeta x.2) ∗
        ⌜ptr_valid_range x.1.1 (syn_vbsize x.2)⌝ ∗ vptr_ok x.1.1 x.2 ∗
        pctx_ptrs K n x.2 x.1.1
    | @PSum _ _ _ 𝔄l EL _ i w K => λ x l,
        pctx_ptrs K n (psum_proj_or i x w) (l +ₗ enum_offset EL 𝔄l i)
    | @PUnionF _ _ _ 𝔄l UL _ _ i w K => λ x l,
        pctx_ptrs K n (union_get i x w) (l +ₗ union_offset UL 𝔄l i)
    | PUniq _ K => λ x l, ptr_bkcell l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) ∗
        ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)) ∧
          syn_vsized_of (uniq_bor_current x)⌝ ∗ vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_ptrs K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    | PShr _ K => λ x l, ptr_bkcell l x.1 (syn_pmeta x.2) ∗
        ⌜ptr_valid_range x.1 (syn_vbsize x.2)⌝ ∗ vptr_ok x.1 x.2 ∗ pctx_ptrs K n x.2 x.1
    | PResUniq _ K => λ x l, ptr_bkcell l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) ∗
        ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x))⌝ ∗
        vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_ptrs K n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    (* The facts that the address of the hole is computed with: the length of the left part
       of a split slice (whose path has a value), its bound. *)
    | PConcatL K _ px => λ xs l, ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗ pctx_ptrs K n (take (px_len px (length xs)) xs) l
    | @PConcatR _ _ _ 𝔄' _ K px => λ xs l, ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗
        pctx_ptrs K n (drop (px_len px (length xs)) xs) (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat)
    | PElem w K => λ xs l, ⌜length xs = 1⌝ ∗ pctx_ptrs K n (hd w xs) l
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ xs l, ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
        pctx_ptrs K n (nth (px_len px 0) xs w) (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat)
    | PAsSlice _ _ K => λ xs l, pctx_ptrs K n (array_to_list xs) l
    | PAsArray k _ w K => λ xs l, ⌜length xs = k⌝ ∗ pctx_ptrs K n (parray_set k w xs) l
    | POpened _ _ _ K => pctx_ptrs K n
    end%I.

  (** ** Laws *)

  (** The referent of a pointer step is aligned to the static alignment of its type. *)
  Lemma vptr_ok_salign {𝔄} l (x: ~~𝔄) : vptr_ok l x -∗ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
  Proof. iIntros "[%Ha _]". iPureIntro. by eapply lm_vmty_aligned. Qed.

  (** Without a trait object, the alignment fact is the static alignment. *)
  Lemma vptr_ok_nodyn {𝔄} l (x: ~~𝔄) :
    syn_kind 𝔄 ≠ MKVtable → vptr_ok l x ⊣⊢ ⌜thin_ptr_aligned l (syn_align 𝔄)⌝.
  Proof.
    intros Hk. rewrite /vptr_ok /vptr_okm lm_vmty_aligned_nodyn //.
    have Hpk := syn_kind_pmeta x. rewrite /pm_vtable_own.
    destruct (syn_pmeta x); simpl in Hpk; [by rewrite /= right_id..|by rewrite -Hpk in Hk].
  Qed.

  Lemma vptr_ok_pmeta_wand {𝔄} l (x x': ~~𝔄) :
    syn_pmeta x = syn_pmeta x' → vptr_ok l x -∗ vptr_ok l x'.
  Proof. intros H. rewrite (vptr_ok_pmeta l x x') //. by iIntros "$". Qed.

  Lemma lty_is_cpd_plug_nonempty' {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt :
    pctx_nonempty K → lty_is_cpd (pctx_plug K lt).
  Proof. by destruct K. Qed.

  Lemma pctx_kind_nonempty {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ ξi x :
    pctx_nonempty K → pctx_kind K (Uniq κ ξi) x = pctx_kind K (Owned 0) x.
  Proof. by destruct K. Qed.

  Lemma pctx_kind_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) m x :
    pctx_uend K = None → pctx_kind K (Owned m) x = Owned (pctx_hmode K m).
  Proof.
    induction K in m, x |- *; simpl; [done|auto|auto|auto| |auto|auto|auto..].
    destruct K; [done| | | | |intros H; exact (IHK 0 _ H)|intros H; exact (IHK 0 _ H)| | | | | |
      intros H; exact (IHK 0 _ H)| | ];
      intros; rewrite pctx_kind_nonempty //; by apply IHK.
  Qed.

  Lemma pctx_kind_uniq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ m x :
    pctx_uend K = Some κ → pctx_kind K (Owned m) x = Uniq κ (pctx_hξi K x).
  Proof.
    induction K in m, x |- *; simpl; [done|auto|auto|auto| |auto|auto|auto..].
    destruct K; [by intros [= ->]| | | | |intros H; exact (IHK 0 _ H)|
      intros H; exact (IHK 0 _ H)| | | | | |intros H; exact (IHK 0 _ H)| | ];
      intros; rewrite pctx_kind_nonempty //; by apply IHK.
  Qed.

  Lemma pctx_vlft_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_no_shr K → pctx_vlft K = None.
  Proof. induction K; simpl; [done|auto|auto|auto| |done|done|naive_solver..]. intros HK. auto. Qed.

  Lemma pctx_vlft_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_no_shr K1 → pctx_vlft (pctx_app K1 K2) = pctx_vlft K2.
  Proof.
    induction K1 in K2 |- *; simpl; try done; naive_solver.
  Qed.

  (** Below a shared reference or a resolved unique borrow, [pctx_blft] is the lifetime of
      the view. *)
  Lemma pctx_blft_app_view {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) β :
    pctx_no_shr K1 → pctx_vlft K2 = Some β → pctx_blft K2 = β →
    pctx_blft (pctx_app K1 K2) = β.
  Proof.
    induction K1 in K2 |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK Hv Hb. rewrite pctx_vlft_app // Hv. done.
  Qed.

  (** Every enclosing borrow lifetime, above the first shared reference, outlives
      [pctx_blft]. *)
  Lemma pctx_blft_incl {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_shr K → κ ∈ pctx_ulfts K → ⊢ pctx_blft K ⊑ κ.
  Proof.
    induction K; simpl; intros HK Hκ; [by apply not_elem_of_nil in Hκ|by auto|by auto|
      by auto| |done|done|naive_solver..].
    rewrite pctx_vlft_noshr //. apply elem_of_cons in Hκ as [->|Hκ].
    - iApply llftl_intersect_incl_l.
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. by iApply IHK.
  Qed.

  (** ** The lifetime of an access ([pctx_olft]) *)

  Lemma lft_incl_subseteq κ κ' : κ' ⊆ κ → ⊢ κ ⊑ κ'.
  Proof.
    intros H. have -> : κ = κ' ⊓ κ by rewrite /meet /llft_intersect; set_solver.
    iApply llftl_intersect_incl_l.
  Qed.

  Lemma lft_intersect_list_subseteq κs κ : κ ∈ κs → κ ⊆ lft_intersect_list κs.
  Proof.
    induction κs as [|κ' κs IH]; [by intros ?%not_elem_of_nil|].
    rewrite elem_of_cons /= /meet /llft_intersect. intros [->|H]; [set_solver|].
    specialize (IH H). set_solver.
  Qed.

  Lemma pctx_olft_uniq {𝔅 𝔄} κ (K: pctx 𝔅 𝔄) o :
    pctx_no_shr K → pctx_olft (PUniq κ K) o =
      (match pctx_fopen K with Some κo => if o then κo else static | None => κ end) ⊓
        pctx_olft K o.
  Proof. intros HK. by rewrite /= pctx_vlft_noshr. Qed.

  Lemma pctx_fopen_okeys {𝔅 𝔄} (K: pctx 𝔅 𝔄) κo : pctx_fopen K = Some κo → κo ∈ pctx_okeys K.
  Proof.
    induction K; simpl; try done; try (by intros; apply IHK);
      try (intros; rewrite ?elem_of_app; by (left + right); apply IHK).
    - intros. rewrite !elem_of_app. right. left. by apply IHK.
    - intros [= ->]. apply elem_of_cons. by left.
  Qed.

  Lemma pctx_fopen_otoks {𝔅 𝔄} (K: pctx 𝔅 𝔄) κo :
    pctx_fopen K = Some κo → κo ∈ (pctx_otoks K).*1.
  Proof.
    induction K; simpl; try done; try (by intros; apply IHK);
      try (intros; rewrite ?fmap_app ?elem_of_app; by (left + right); apply IHK).
    - intros. rewrite !fmap_app !elem_of_app. right. left. by apply IHK.
    - intros [= ->]. apply elem_of_cons. by left.
  Qed.

  (** The intersection of the lifetimes kept alive by the opened nodes of the frame of [K],
      with [pctx_olft K false], includes [pctx_olft K true]. *)
  Lemma pctx_olft_true_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K →
    pctx_olft K true ⊆ pctx_olft K false ⊓ lft_intersect_list (pctx_otoks K).*1.
  Proof.
    rewrite /meet /llft_intersect.
    induction K; simpl; intros HK; try done;
      rewrite ?fmap_app ?lft_intersect_list_app /meet /llft_intersect; try set_solver.
    - rewrite pctx_vlft_noshr //. specialize (IHK HK).
      destruct (pctx_fopen K) as [κo|] eqn:Hf; [|set_solver].
      have := lft_intersect_list_subseteq _ _ (pctx_fopen_otoks K κo Hf). set_solver.
  Qed.

  Lemma pctx_olft_true {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K →
    ⊢ pctx_olft K false ⊓ lft_intersect_list (pctx_otoks K).*1 ⊑ pctx_olft K true.
  Proof. intros. by apply lft_incl_subseteq, pctx_olft_true_subseteq. Qed.

  Local Lemma pctx_gmovable_olft {𝔅 𝔄} (K: pctx 𝔅 𝔄) b :
    pctx_gmovable K b → pctx_olft K false = static ∧ pctx_vlft K = None ∧
      (b = false → is_Some (pctx_fopen K)).
  Proof.
    induction K in b |- *; simpl; try done; try (by apply IHK).
    - by destruct b.
    - intros H. destruct (IHK false H) as (Ho & Hv & Hf). rewrite Hv Ho.
      destruct (Hf eq_refl) as [κo ->]. split_and!; [|done|done].
      rewrite /meet /llft_intersect /static /llft_empty. set_solver.
    - intros H. destruct (IHK true H) as (Ho & Hv & _). split_and!; [done|done|]. by eexists.
  Qed.

  (** At a position a leaf can be moved out of ([pctx_movable]: every unique borrow on the
      path is above an opened node), the access needs no alive lifetime. *)
  Lemma pctx_olft_movable {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_movable K → pctx_olft K false = static.
  Proof. intros H. by destruct (pctx_gmovable_olft K true H) as [-> _]. Qed.

  Lemma pctx_olft_movable_guard {𝔅 𝔄} (K: pctx 𝔅 𝔄) (G: iProp Σ) :
    pctx_movable K → ⊢ G &&{↑NllftG}&&> @[pctx_olft K false].
  Proof.
    intros H. rewrite pctx_olft_movable // -llftl_tok_unit_equiv. iApply guards_true.
  Qed.

  (** ** The lifetimes [pctx_lft] and [pctx_ulft] *)

  (** No opened node ([POpened]) on the path: below a shared reference, from the
      well-formedness of the place ([pctx_no_opened_shr_of_wf]), from the values of the
      reference ([pctx_vin_no_opened], [typing/place_pshr.v]), or from a view
      ([view_pctx_no_opened], [typing/place_res_ops.v]). *)
  Fixpoint pctx_no_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PSliceAt _ _ _ K | PAsSlice _ _ K
    | PAsArray _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K => pctx_no_opened K
    | POpened _ _ _ _ => false
    end.

  Lemma pctx_lft'_mono_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ κ' :
    κ ⊆ κ' → pctx_lft' K κ ⊆ pctx_lft' K κ'.
  Proof.
    induction K in κ, κ' |- *; cbn [pctx_lft']; intros H; try done; try by apply IHK.
    all: apply IHK; unfold meet, llft_intersect; set_solver.
  Qed.

  (** No opened node in a view ([OpenedLty] is well-formed only outside views, [lty_wfg]). *)
  Lemma pctx_no_opened_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    wp_view s = true → lty_wfg s (pctx_plug K lt) → pctx_no_opened K.
  Proof.
    induction K in s, lt |- *; cbn [pctx_plug pctx_no_opened]; intros Hv; [done|..];
      first [rewrite lty_wfg_struct ltys_wfg_app; intros (_ & _ & _ & _ & _ & _ & H & _); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & _ & Hv' & _); by rewrite Hv in Hv'
            |intros (_ & _ & _ & H); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & _ & H); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & _ & H & _); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & _ & _ & H); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & _ & _ & _ & H); by eapply IHK; [|exact H]
            |intros (_ & _ & _ & H); apply foldr_and_hlist_set_at in H; destruct H as [_ H]; by eapply IHK; [|exact H]].
  Qed.

  (** No opened node below a shared reference of a well-formed place. *)
  Lemma pctx_no_opened_shr_of_wf {𝔅 𝔄 ℭ} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) → pctx_no_opened K2.
  Proof. intros H. apply lty_wf_shr_inner in H. by eapply pctx_no_opened_of_wfg; [|exact H]. Qed.

  Lemma pctx_lft'_union_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ κ' :
    pctx_lft' K (κ ⊓ κ') ⊆ κ ⊓ pctx_lft' K κ'.
  Proof.
    induction K in κ' |- *; cbn [pctx_lft']; try done; try (by apply IHK).
    all: unfold meet, llft_intersect in *.
    1-3: etrans; [|apply IHK]; apply pctx_lft'_mono_subseteq; unfold meet, llft_intersect; set_solver.
    set_solver.
  Qed.

  Lemma pctx_lft'_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_lft' K κ ⊆ κ ⊓ pctx_lft K.
  Proof.
    etrans; [|apply pctx_lft'_union_subseteq]. apply pctx_lft'_mono_subseteq.
    unfold meet, llft_intersect. set_solver.
  Qed.

  Lemma pctx_lft'_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) κ :
    pctx_lft' (pctx_app K1 K2) κ = pctx_lft' K2 (pctx_lft' K1 κ).
  Proof. induction K1 in K2, κ |- *; simpl; auto. Qed.

  Lemma pctx_lft'_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ κ' :
    κ' ⊆ κ → ⊢ pctx_lft' K κ ⊑ pctx_lft' K κ'.
  Proof. intros H. apply lft_incl_subseteq. by apply pctx_lft'_mono_subseteq. Qed.

  Lemma pctx_lft_shr {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_lft (PShr κ K) = pctx_lft' K κ.
  Proof. rewrite /pctx_lft /=. f_equal. unfold meet, llft_intersect. set_solver. Qed.

  Lemma pctx_lft_res {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_lft (PResUniq κ K) = pctx_lft' K κ.
  Proof. rewrite /pctx_lft /=. f_equal. unfold meet, llft_intersect. set_solver. Qed.

  (** Below no opened node, [pctx_lft' K κ] is [κ] and the lifetimes of the path. *)
  Lemma pctx_lft'_no_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_opened K → pctx_lft' K κ = κ ⊓ pctx_lft K.
  Proof.
    rewrite /pctx_lft. induction K in κ |- *; cbn [pctx_lft' pctx_no_opened]; intros HK;
      try done; try by apply IHK.
    1: by unfold meet, llft_intersect; set_solver.
    all: rewrite (IHK (κ ⊓ _)) // (IHK (static ⊓ _)) //; unfold meet, llft_intersect; set_solver.
  Qed.

  (** Below no shared reference and no resolved unique borrow, [pctx_lft' K κ] has [κ] if
      there is no opened node on the path ([pctx_fopen]). *)
  Lemma pctx_lft'_fopen {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_shr K →
    pctx_lft' K κ = (match pctx_fopen K with Some _ => static | None => κ end) ⊓ pctx_lft K.
  Proof.
    rewrite /pctx_lft. induction K in κ |- *; cbn [pctx_lft' pctx_no_shr pctx_fopen]; intros HK;
      try done; try by apply IHK.
    - unfold meet, llft_intersect. set_solver.
    - rewrite (IHK (κ ⊓ _)) // (IHK (static ⊓ _)) //. unfold meet, llft_intersect.
      destruct (pctx_fopen K); set_solver.
    - unfold meet, llft_intersect. set_solver.
  Qed.

  Lemma pctx_lft'_incl {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_no_opened K → ⊢ pctx_lft' K κ ⊑ κ.
  Proof. intros HK. rewrite pctx_lft'_no_opened //. iApply llftl_intersect_incl_l. Qed.

  Lemma pctx_slft_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_opened K → pctx_slft K κ ⊆ pctx_lft' K κ.
  Proof.
    induction K in κ |- *; cbn [pctx_slft pctx_lft' pctx_no_opened]; intros HK;
      try done; try by apply IHK.
    etrans; [by apply IHK|]. apply pctx_lft'_mono_subseteq. unfold meet, llft_intersect. set_solver.
  Qed.

  Lemma pctx_lft'_slft {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_opened K → ⊢ pctx_lft' K κ ⊑ pctx_slft K κ.
  Proof. intros HK. apply lft_incl_subseteq. by apply pctx_slft_subseteq. Qed.

  Lemma pctx_lft'_uend_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ κ' :
    pctx_uend K = Some κ → κ ⊆ pctx_lft' K κ'.
  Proof.
    induction K in κ' |- *; cbn [pctx_uend pctx_lft']; intros Hu; try done; try by apply IHK.
    destruct K; [injection Hu as <-; cbn [pctx_lft']; unfold meet, llft_intersect; set_solver|by apply IHK..].
  Qed.

  Lemma pctx_lft_uend_subseteq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_uend K = Some κ → κ ⊆ pctx_lft K.
  Proof. apply pctx_lft'_uend_subseteq. Qed.

  (** At the whole referent of a unique borrow at [κ], [pctx_lft] includes [κ]. *)
  Lemma pctx_lft_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_uend K = Some κ → ⊢ pctx_lft K ⊑ κ.
  Proof. intros Hu. apply lft_incl_subseteq. by apply pctx_lft_uend_subseteq. Qed.

  Lemma pctx_ulft_lft {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : ⊢ pctx_ulft K lt ⊑ pctx_lft K.
  Proof. iApply llftl_intersect_incl_l. Qed.

  Lemma pctx_ulft_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ lt :
    pctx_uend K = Some κ → ⊢ pctx_ulft K lt ⊑ κ.
  Proof. intros Hu. iApply llftl_incl_trans; [iApply pctx_ulft_lft|]. by iApply pctx_lft_uend. Qed.

  (** At the whole referent of a unique borrow, [pctx_ulft] includes the lifetime of the folded
      type of the hole. *)
  Lemma pctx_ulft_uend_fold {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ lt :
    pctx_uend K = Some κ → ⊢ pctx_ulft K lt ⊑ ty_lft (lty_fold lt).
  Proof. intros Hu. rewrite /pctx_ulft Hu. iApply llftl_intersect_incl_r. Qed.

  Lemma pctx_ulft_uend_fold_l {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ lt κx :
    pctx_uend K = Some κ → ⊢ pctx_ulft K lt ⊓ κx ⊑ ty_lft (lty_fold lt).
  Proof.
    intros Hu. iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply pctx_ulft_uend_fold.
  Qed.

  (** Below no shared reference and no resolved unique borrow, [pctx_lft] includes the
      lifetime of the access ([pctx_olft] at [o = false]). *)
  Lemma pctx_lft_olft {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_shr K → ⊢ pctx_lft K ⊑ pctx_olft K false.
  Proof.
    intros HK. apply lft_incl_subseteq. revert HK. rewrite /pctx_lft.
    induction K; cbn [pctx_lft' pctx_olft pctx_no_shr]; intros HK; try done; try (by apply IHK);
      try (apply IHK; naive_solver).
    rewrite pctx_vlft_noshr // pctx_lft'_fopen //. specialize (IHK HK).
    rewrite /pctx_lft in IHK. unfold meet, llft_intersect in *.
    destruct (pctx_fopen K); set_solver.
  Qed.

  (** A new blocked (or shared-blocked) lifetime [α] below [pctx_blft K] is below every
      enclosing borrow lifetime. *)
  Lemma pat_ok_blft {𝔅 𝔄} (K: pctx 𝔅 𝔄) α p :
    pctx_no_shr K → pat_blk_lfts p = [α] →
    α ⊑ pctx_blft K -∗ [∗ list] κ ∈ pctx_ulfts K, pat_ok κ p.
  Proof.
    iIntros (HK Hp) "#Incl". iApply big_sepL_intro. iIntros "!>" (i κ Hi).
    rewrite /pat_ok Hp big_sepL_singleton. iApply (llftl_incl_trans with "Incl").
    iApply pctx_blft_incl; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma pat_ok_ulfts_leaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    ⊢ [∗ list] κ ∈ pctx_ulfts K, pat_ok κ PatLeaf.
  Proof. iApply big_sepL_intro. iIntros "!>" (i κ Hi). iApply pat_ok_leaf. Qed.

  Lemma pctx_dlev_mode {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_dlev K = pctx_mode K 0.
  Proof. induction K; simpl; first [done|rewrite IHK (pctx_mode_add K (0 + 1)); lia]. Qed.

End pctx_fun.

(** * The address of the hole *)

Section wp_pctx.
  Context `{!typeG Σ}.

  (** The whole referent of the last unique borrow is on an empty tail path below it. *)
  Lemma pctx_uend_ptail {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ c : pctx_uend K = Some κ → pctx_ptail K c.
  Proof.
    induction K in c |- *; simpl; try done; try by apply IHK.
    destruct K; try done; by apply IHK.
  Qed.

  (** A tail path has no split, and its tails of a trait-object kind have the metadata of the
      root ([pctx_mok]). *)
  Lemma pctx_fat_mok {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_fat K true = true → pctx_mokb K true b.
  Proof.
    induction K; simpl; try done; try by apply IHK.
    intros [Hu ?]%andb_prop. split; [done|]. rewrite Hu. by apply IHK.
  Qed.

  (** The referent of the last pointer step is at a valid range of the size of its value. *)
  Lemma pctx_ptrs_uend_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x l :
    pctx_uend K = Some κ →
    pctx_ptrs K n x l -∗ ⌜ptr_valid_range (pctx_thin_ptr K n x l) (syn_vbsize (pctx_get K x))⌝.
  Proof.
    induction K in x, l |- *; simpl; try done; intros Hu;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK);
      try (iIntros "(_ & _ & Ptrs)"; by iApply IHK); try (iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK).
    destruct K; simpl in *; [by iIntros "(_ & [% _] & _)"|..];
      iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK.
  Qed.

  (** The type of the referent of the last pointer step has valid pointers ([syn_vsized]: it
      is not a slice of unsized elements, [ty_vvalid_vsized]). *)
  Lemma pctx_ptrs_uend_vsized {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x l :
    pctx_uend K = Some κ → pctx_ptrs K n x l -∗ ⌜syn_vsized 𝔅⌝.
  Proof.
    induction K in x, l |- *; simpl; try done; intros Hu;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK);
      try (iIntros "(_ & _ & Ptrs)"; by iApply IHK); try (iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK).
    destruct K; simpl in *; [by iIntros "(_ & [_ %] & _)"|..];
      iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK.
  Qed.


  Local Lemma pctx_ptrs_valid_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) x l :
    pctx_ptrs K (syn_bsize 𝔅) x l -∗
    ⌜syn_sized 𝔅 → ptr_valid_range l (syn_vbsize x) →
      ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝.
  Proof.
    induction K in x, l |- *; simpl.
    - iIntros "_". iPureIntro. intros ? Hl. by rewrite syn_vbsize_sized in Hl.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      apply IH; [done|]. by apply struct_field_vbound.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros ? _. by apply IH.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
      apply IH; [done|]. rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /psum_proj_or. exact Hl'.
    - iIntros "(_ & [%Hv _] & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros ? _. by apply IH.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros ? _. by apply IH.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros ? _. by apply IH.
    - iIntros "([_ %Hk] & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      apply IH; [done|]. eapply ptr_valid_range_le; [exact Hl|]. simpl.
      rewrite length_take_le //. by apply Nat.mul_le_mono_r.
    - iIntros "(%Hp & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      apply IH; [done|]. eapply ptr_valid_range_shift; [exact Hl|]. simpl.
      destruct Hp as (_ & Hk). rewrite length_drop -Nat.mul_add_distr_r.
      apply Nat.mul_le_mono_r. apply (le_add_sub_le _ _ Hk).
    - iIntros "(%Hp & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      simpl in Hl. rewrite Hp Nat.mul_1_l in Hl. apply IH; [done|].
      by rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      apply IH; [done|]. simpl. by rewrite length_array_to_list -syn_bsize_array.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply union_offset_bound. }
      apply IH; [done|]. rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /union_get. exact Hl'.

    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. done.
    - iIntros "(%Hk & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros ? Hl.
      apply IH; [done|]. rewrite (_: ∀ y: ~~(arrayₛ k 𝔄), syn_vbsize y = syn_bsize (arrayₛ k 𝔄)) //.
      rewrite syn_bsize_array -Hk. exact Hl.
    - iIntros "([_ %Hk] & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hsz Hl.
      apply IH; [done|]. simpl in Hl.
      match goal with |- ptr_valid_range _ (@syn_vbsize ?A ?y) =>
        have Hl' : ptr_valid_range (l +ₗ (px_len px 0 * syn_bsize A)%nat) (syn_bsize A) end.
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hk. }
      rewrite syn_vbsize_sized; [done|]. by eapply ptr_valid_range_sized.
  Qed.

  (** The location of the hole (of a sized type) is valid, if the place is at a valid
      location. *)
  Lemma pctx_ptrs_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) x l :
    pctx_ptrs K (syn_bsize 𝔅) x l -∗
    ⌜syn_sized 𝔅 → ptr_valid_range l (pctx_size K (syn_bsize 𝔅)) →
      ptr_valid_range (pctx_thin_ptr K (syn_bsize 𝔅) x l) (syn_bsize 𝔅)⌝.
  Proof.
    iIntros "Ptrs". iDestruct (pctx_ptrs_valid_gen with "Ptrs") as %H. iPureIntro.
    rewrite pctx_size_bsize. intros ? Hl. apply H; [done|].
    by rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
  Qed.

  (** A value of a type has a valid layout ([lm_valid]: e.g. not a struct with a trait-object
      tail): the range of its size is valid. *)
  Lemma ty_vvalid_lm_valid {𝔄} (ty: type 𝔄) l x : ty_vvalid ty l x → lm_valid (syn_meta 𝔄).
  Proof.
    intros Hv%ty_vvalid_range. apply (lm_vmty_invalid_size l _ (syn_pmeta x)).
    by rewrite /ty_vsize -ty_vmty_eq in Hv.
  Qed.

  (** The tail of a struct with an unsized tail is aligned if the struct is: it is at a multiple
      of its alignment, which divides that of the struct. *)
  Lemma thin_ptr_aligned_tstruct_tail L 𝔄lb 𝔄 l pm :
    thin_ptr_aligned l (syn_align (tstructₛ L (𝔄lb ++ [𝔄]))) →
    thin_ptr_aligned (l +ₗ struct_goffset L true (𝔄lb ++ [𝔄]) pm (length 𝔄lb)) (syn_align 𝔄).
  Proof.
    rewrite syn_align_tstruct /struct_goffset tstruct_goffsets_snoc lookup_app_r;
      [|by rewrite length_tstruct_offsets]. rewrite length_tstruct_offsets Nat.sub_diag /=.
    intros Hal. apply (thin_ptr_aligned_field _ _ _ _ Hal); [|apply Nat.divide_lcm_r].
    etrans; [apply tail_align_divide|apply align_up_divide, tail_align_pos].
  Qed.

  (** A field of an aligned struct of a valid layout is aligned: it is at a multiple of its
      alignment, which divides that of the struct. *)
  Lemma thin_ptr_aligned_gfield L u 𝔄lb 𝔄 𝔄la l pm :
    lm_valid (syn_meta (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) →
    thin_ptr_aligned l (syn_align (gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) →
    thin_ptr_aligned (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) pm (length 𝔄lb)) (syn_align 𝔄).
  Proof.
    intros Hv Hal. destruct u.
    2: { rewrite /struct_goffset. apply (thin_ptr_aligned_struct_field _ _ _ 𝔄); [|done].
      rewrite lookup_app_r // Nat.sub_diag //. }
    destruct 𝔄la as [|𝔄' 𝔄la _] using rev_ind.
    { by apply thin_ptr_aligned_tstruct_tail. }
    rewrite app_comm_cons app_assoc in Hv Hal |- *.
    set hs := 𝔄lb ++ 𝔄 :: 𝔄la.
    rewrite syn_align_tstruct in Hal.
    have [_ [Hwf _]] := tstruct_lay_wf L hs.
    apply mty_wf_tuple_inv in Hwf as (_ & _ & _ & _ & _ & Hfa).
    have Hj : (length 𝔄lb < length (tstruct_lay L hs).(sl_offsets))%nat.
    { rewrite length_tstruct_offsets /hs length_app /=. lia. }
    destruct (lookup_lt_is_Some_2 _ _ Hj) as [o Ho].
    have Hf : zip (tstruct_lay L hs).(sl_offsets) (syn_mty <$> hs) !! length 𝔄lb = Some (o, syn_mty 𝔄).
    { rewrite lookup_zip_with Ho /= list_lookup_fmap /hs lookup_app_r // Nat.sub_diag //. }
    destruct (Forall_lookup_1 _ _ _ _ Hfa Hf) as [Ho' Ha'].
    have -> : struct_goffset L true (hs ++ [𝔄']) pm (length 𝔄lb) = o.
    { rewrite /struct_goffset tstruct_goffsets_snoc lookup_app_l // Ho //. }
    apply (thin_ptr_aligned_field _ _ _ _ Hal); [done|].
    rewrite /hl_full_align. etrans; [exact Ha'|apply Nat.divide_lcm_l].
  Qed.

  (** The static alignment of a slice is that of its elements if they are sized, otherwise 1. *)
  Lemma syn_align_slice_or 𝔄 : syn_sized 𝔄 ∨ syn_align (sliceₛ 𝔄) = 1.
  Proof. rewrite /syn_sized /syn_align /syn_mty /=. destruct (syn_meta 𝔄); [left|right..]; done. Qed.

  Lemma thin_ptr_aligned_slice_shift 𝔄 l k :
    thin_ptr_aligned l (syn_align (sliceₛ 𝔄)) →
    thin_ptr_aligned (l +ₗ (k * syn_bsize 𝔄)%nat) (syn_align (sliceₛ 𝔄)).
  Proof.
    destruct (syn_align_slice_or 𝔄) as [Hs| ->]; [|intros; apply thin_ptr_aligned_1].
    have ? : Sized 𝔄 := Hs. rewrite syn_align_slice. intros Hal.
    apply thin_ptr_aligned_shift_nat; [done|]. apply Nat.divide_mul_r.
    apply mty_align_divide, syn_mty_wf.
  Qed.

  (** A struct at a valid range has a valid layout. *)
  Lemma gstruct_vbsize_lm_valid L u 𝔄l (x: ~~(gstructₛ L u 𝔄l)) l :
    ptr_valid_range l (syn_vbsize x) → lm_valid (syn_meta (gstructₛ L u 𝔄l)).
  Proof.
    destruct u; [apply (lm_vmty_invalid_size l _ (syn_pmeta x))|]. intros _. by rewrite /= /struct_meta.
  Qed.

  (** The static alignment of the hole of an aligned place at a valid range: the referents of
      the pointer steps are aligned ([vptr_ok]); the fields, payloads, union fields and
      elements are at multiples of their alignments (the valid ranges give the validity of the
      layouts of the structs, [thin_ptr_aligned_gfield]). *)
  Lemma pctx_ptrs_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_sized K →
    pctx_ptrs K n x l -∗
    ⌜ptr_valid_range l (syn_vbsize x) → thin_ptr_aligned l (syn_align 𝔄) →
      thin_ptr_aligned (pctx_thin_ptr K n x l) (syn_align 𝔅)⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l' K IH px|𝔅 𝔄s w K IH
      |𝔅 𝔄s n' Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in x, l |- *; simpl; intros HS.
    - iIntros "_". by iPureIntro.
    - iIntros "Ptrs". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros Hl Hal.
      apply IH'; [by apply struct_field_vbound|].
      apply thin_ptr_aligned_gfield; [by eapply gstruct_vbsize_lm_valid|done].
    - iIntros "(_ & %Hv & #Vp & Ptrs)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "Ptrs". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros Hl Hal.
      have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
      apply IH'; [|by apply thin_ptr_aligned_enum_payload].
      rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /psum_proj_or. exact Hl'.
    - iIntros "(_ & [%Hv _] & #Vp & Ptrs)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "(_ & %Hv & #Vp & Ptrs)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - destruct HS as [_ HS].
      iIntros "(_ & %Hv & #Vp & Ptrs)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "([_ %Hk] & Ptrs)". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'; [|done]. eapply ptr_valid_range_le; [exact Hl|]. simpl.
      rewrite length_take_le //. by apply Nat.mul_le_mono_r.
    - iIntros "(%Hp & Ptrs)". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'; [|by apply thin_ptr_aligned_slice_shift].
      eapply ptr_valid_range_shift; [exact Hl|]. simpl.
      destruct Hp as (_ & Hk). rewrite length_drop -Nat.mul_add_distr_r.
      apply Nat.mul_le_mono_r. apply (le_add_sub_le _ _ Hk).
    - destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs.
      iIntros "(%Hp & Ptrs)". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro.
      intros Hl Hal. simpl in Hl. rewrite Hp Nat.mul_1_l in Hl. apply IH'.
      + by rewrite syn_vbsize_sized.
      + by rewrite -syn_align_slice.
    - iIntros "Ptrs". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros Hl Hal.
      apply IH'; [simpl; by rewrite length_array_to_list -syn_bsize_array|].
      rewrite syn_align_array in Hal.
      destruct (syn_align_slice_or 𝔄s) as [Hs| ->]; [|apply thin_ptr_aligned_1].
      have ? : Sized 𝔄s := Hs. by rewrite syn_align_slice.
    - iIntros "Ptrs". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro. intros Hl Hal.
      have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply union_offset_bound. }
      apply IH'; [|by apply thin_ptr_aligned_union_field].
      rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /union_get. exact Hl'.
    - iIntros "Ptrs". iApply (IH with "Ptrs"). done.
    - destruct HS as [Hs HS]. have ? : Sized Aa := Hs.
      iIntros "(%Hk & Ptrs)". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'.
      + rewrite (_: ∀ y: ~~(arrayₛ ka Aa), syn_vbsize y = syn_bsize (arrayₛ ka Aa)) //.
        rewrite syn_bsize_array -Hk. exact Hl.
      + by rewrite syn_align_array -syn_align_slice.
    - destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs.
      iIntros "([_ %Hk] & Ptrs)". iDestruct (IH _ _ HS with "Ptrs") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'.
      + rewrite syn_vbsize_sized //. eapply ptr_valid_range_shift; [exact Hl|]. simpl.
        rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hk.
      + rewrite -syn_align_slice. by apply thin_ptr_aligned_slice_shift.
  Qed.

End wp_pctx.

(** * Opening a compound place, switching to a node chosen when closing *)

Section cpd_gen.
  Context `{!typeG Σ}.

  (** [ltype_bown_obs], keeping the node. *)
  Lemma ltype_bown_obs_keep {iv: bool} {o 𝔄} (lt: lty 𝔄) k v p r bπ d g tid l :
    k ≠ UNone → lty_uniq_bor_ok k lt → lty_rok lt p r →
    prfn_mobs r -∗ ltype_obown o false v iv lt 0 p r bπ d g tid l -∗
    ◇ (⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩ ∗ ⌜prfn_bok r bπ⌝ ∗
      ltype_obown o false v iv lt 0 p r bπ d g tid l).
  Proof.
    intros Hk Hu Hr. iIntros "#Mo N".
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_dep (o:=o) lt false v 0 p r bπ d g tid l)
      with "N") as "[N %Hd]".
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pins (o:=o) lt k v 0 p r bπ d g tid l Hk Hu Hr)
      with "N") as "[N %Hp]".
    have H : prfn_mobs r ∗ ltype_obown o false v iv lt 0 p r bπ d g tid l ⊢
      ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩.
    { iIntros "[Mo N]". by iApply (ltype_bown_obs with "Mo N"). }
    iDestruct (bi.persistent_entails_r _ _ H with "[$Mo $N]") as "[[_ N] >#Hb]".
    iModIntro. iFrame "Hb N". iPureIntro. by split.
  Qed.

  (** The child of the node of a nested unique borrow ([uniq_node], [uniq_bnode]) at the tree
      pinned in the state of its body, and the interpretation in [Uniq] mode in the body
      ([o = true]). *)
  Lemma uown_t_own {𝔄} (lt: lty 𝔄) κ ξi p r tπ d g tid l :
    uown_t lt (ltype_obown true false true false lt 0) (ltype_own_ogcp true false false false lt (Uniq κ ξi))
      κ ξi p r tπ d g tid l ⊢ ltype_own_ogcp true false false false lt (Uniq κ ξi) p r d g tid l.
  Proof. iIntros "C". iApply ltype_uown_t_ex. by iExists tπ. Qed.

  Lemma own_uown_t {𝔄} (lt: lty 𝔄) κ ξi p r d g tid l :
    ltype_own_ogcp true false false false lt (Uniq κ ξi) p r d g tid l ⊢
      ∃ tπ, ⌜prfn_bdep r tπ⌝ ∗
      uown_t lt (ltype_obown true false true false lt 0) (ltype_own_ogcp true false false false lt (Uniq κ ξi))
        κ ξi p r tπ d g tid l.
  Proof.
    rewrite ltype_uown_t_ex. iIntros "[%tπ C]".
    iDestruct (bi.persistent_entails_r _ _ (ltype_uown_t_dep lt κ ξi p r tπ d g tid l) with "C")
      as "[C %Hd]".
    iExists tπ. by iFrame.
  Qed.

  (** As [cpd_rebody] ([ltype.v]), with the new node chosen by the closer, and extending the
      reservation by [ζl'] (the tokens for [ζl'] are handed to a view shift that produces the
      new contents, at a byte tree related to the new refinement). The node of the old body is
      at a tree that agrees with the body's ([cpd_contents]). *)
  Lemma cpd_rebody_gen {𝔄} κ ξi (ty: type 𝔄) p
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (r: prfn 𝔄) d g tid l E G :
    Timeless G → ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    cpd_own κ ξi ty p node r d g tid l ={E}=∗ ∃ κp (x₀: ~~𝔄) tπ,
      ⌜cpd_meta ty r x₀ l⌝ ∗ prfn_mobs r ∗ uniq_pat_lft κ κp ∗ ▷ pat_ok κp p ∗
      ▷ guarded_upd lazyE @[ty_lft ty]
        (⧖(S d `max` g) ∗ ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ node p r tπ' d g tid l) ∗
      (∀ (node': lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
         p' (r': prfn 𝔄) d' g' ζl' q (R: iProp Σ),
         ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' (ζl ++ ζl')⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗
         ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
         q:+[ζl'] -∗
         (q:+[ζl'] ={E}=∗ ∃ bπ', ⟨π, pbrel (prfn_den r' π) (bt_bytes (bπ' π))⟩ ∗
           ⌜prfn_bok r' bπ'⌝ ∗
           ▷ pat_ok κp p' ∗
           ▷ cpd_contents κp ty (syn_pmeta x₀) node' p' r' bπ' d' g' tid l ∗ R)
         ={E}=∗ cpd_own κ ξi ty p' node' r' d' g' tid l ∗ G ∗ R).
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Gk G".
    iIntros "(%x₀ & %κp & %γ & %γf & %idx & %ζl & #Incl & %Hr & %Hcm & #Mo & Tok & [%tπ0 [Gh %Hdep0]] & Tf & ⧗ & #Bor)".
    iMod (cpd_rtok_rsv with "LFT PROPH UNIQ Gk G Tok Bor") as "[Tok G]"; [done|].
    iMod (proph_idx_bor_gen_rsv_acc_rebody_ext with "LFT PROPH UNIQ Gk Tok Bor G")
      as (wπ) "[Body Close]"; [done..|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r1) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (t1) "(#Ok & _ & >%Hw & _ & >Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
    iModIntro. iExists κp, x₀, t1. iFrame "Incl Ok Mo". iSplit; [done|].
    iSplitL "Upd"; [iNext; by iApply cpd_contents_guarded|].
    iIntros (node' p' r' d' g' ζl' q R Hr' Hpm) "#Hsm ζl' VS".
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf') "Tf'".
    (* The state is updated after [VS] gives the new tree; the owner's half of the state comes
       back through the frame of the closer. *)
    iMod ("Close" $! (uniq_cell x₀ d' g' γ) ζl' q (cpd_gbody κp γf' ty (syn_pmeta x₀) node' tid l)
      (R ∗ ∃ tπ, cpd_state γ p' r' tπ)%I
      with "[Tf] ζl' [Gh Gh' VS]") as (idx') "(Tok & #Bor' & $ & $ & Gh)".
    { iIntros "!>" (c2 w2) "Q". iModIntro. iNext. iRight. iFrame "Tf".
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    { iIntros "ζl'". iMod ("VS" with "ζl'") as (bπ') "(#Hb & %Hbd & Ok' & Upd' & $)".
      iMod (ghost_var_update_halves (lstate_t p' r' bπ') with "Gh Gh'") as "[Gh Gh']".
      iModIntro. iExists (λ π, (prfn_den r' π, (bt_bytes (bπ' π), (uniq_cell x₀ d' g' γ).2.2))).
      iSplitR; [by iApply (uniq_pc_upd_rfn_upd with "Hsm Hb")|].
      iSplitR "Gh"; last first.
      { iExists bπ'. iFrame "Gh". iPureIntro. apply (proj1 Hbd). }
      iNext. iLeft. rewrite cpd_body_cell. iExists p', r', bπ'. iFrame.
      iSplit; [done|]. iSplit; iPureIntro; [done|exact Hbd]. }
    iModIntro. iExists x₀, κp, γ, γf', idx', (ζl ++ ζl'). iFrame "∗#".
    iSplit; [iPureIntro; by apply Hr'|]. iSplit.
    { iPureIntro. destruct Hcm as (Hm & Hv & Ha). split_and!; [by rewrite Hpm|done|done]. }
    by iApply (prfn_mobs_change with "Hsm Mo").
  Qed.
End cpd_gen.

(** * The access *)

Section pctx_acc.
  Context `{!typeG Σ}.

  (** Below a context of a sized hole, the refinement has the metadata of the value. *)
  Lemma pctx_rfn_pmeta_sized {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r :
    pctx_swf K → pctx_tpmok K → syn_sized 𝔅 → prfn_pmeta (pctx_rfn K x ζm q r) = syn_pmeta x.
  Proof. intros. apply pctx_rfn_pmeta_get; [done|done|by apply prfn_pmeta_syn_sized]. Qed.

  Lemma pctx_rfn_pmeta_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r r' :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r' = prfn_pmeta r →
    prfn_pmeta (pctx_rfn K x ζm q r') = prfn_pmeta (pctx_rfn K x ζm q r).
  Proof. intros ?? Hr. by rewrite !pctx_rfn_rpmeta // Hr. Qed.

  (** ** The pointer cells on the path at their bytes

      An access gives the pointer cells on the path out and takes them back at the same
      backends and bytes [bss] (one pair per pointer step, in the order of the path): the
      byte states of the nodes record the bytes, and a cell below an unfolded union is at the
      backend of its storage. *)
  Fixpoint pctx_bptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → thin_ptr → list (bkend * list abyte) → iProp Σ :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr → list (bkend * list abyte) → iProp Σ with
    | PHole => λ _ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x l,
        pctx_bptrs K n (phd (psepr x)) (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb))
    | GPOwn _ _ K => λ x l bss,
        match bss with
        | (bkp, bs) :: bss' => bk_wf bkp ∗ ptr_vcell_atb bkp l x.1.1 (syn_pmeta x.2) bs ∗
            ⌜ptr_valid_range x.1.1 (syn_vbsize x.2)⌝ ∗ vptr_ok x.1.1 x.2 ∗
            pctx_bptrs K n x.2 x.1.1 bss'
        | [] => False
        end
    | @PSum _ _ _ 𝔄l EL _ i w K => λ x l,
        pctx_bptrs K n (psum_proj_or i x w) (l +ₗ enum_offset EL 𝔄l i)
    | @PUnionF _ _ _ 𝔄l UL _ _ i w K => λ x l,
        pctx_bptrs K n (union_get i x w) (l +ₗ union_offset UL 𝔄l i)
    | PUniq _ K => λ x l bss,
        match bss with
        | (bkp, bs) :: bss' => bk_wf bkp ∗ ptr_vcell_atb bkp l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) bs ∗
            ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)) ∧
              syn_vsized_of (uniq_bor_current x)⌝ ∗ vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
            pctx_bptrs K n (uniq_bor_current x) (uniq_bor_thin_ptr x) bss'
        | [] => False
        end
    | PShr _ K => λ x l bss,
        match bss with
        | (bkp, bs) :: bss' => bk_wf bkp ∗ ptr_vcell_atb bkp l x.1 (syn_pmeta x.2) bs ∗
            ⌜ptr_valid_range x.1 (syn_vbsize x.2)⌝ ∗ vptr_ok x.1 x.2 ∗ pctx_bptrs K n x.2 x.1 bss'
        | [] => False
        end
    | PResUniq _ K => λ x l bss,
        match bss with
        | (bkp, bs) :: bss' => bk_wf bkp ∗ ptr_vcell_atb bkp l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) bs ∗
            ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x))⌝ ∗
            vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
            pctx_bptrs K n (uniq_bor_current x) (uniq_bor_thin_ptr x) bss'
        | [] => False
        end
    | PConcatL K _ px => λ xs l bss, ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗ pctx_bptrs K n (take (px_len px (length xs)) xs) l bss
    | @PConcatR _ _ _ 𝔄' _ K px => λ xs l bss, ⌜px_ok px ∧ px_len px (length xs) ≤ length xs⌝ ∗
        pctx_bptrs K n (drop (px_len px (length xs)) xs) (l +ₗ (px_len px (length xs) * syn_bsize 𝔄')%nat) bss
    | PElem w K => λ xs l bss, ⌜length xs = 1⌝ ∗ pctx_bptrs K n (hd w xs) l bss
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ xs l bss, ⌜px_ok px ∧ px_len px 0 < length xs⌝ ∗
        pctx_bptrs K n (nth (px_len px 0) xs w) (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat) bss
    | PAsSlice _ _ K => λ xs l, pctx_bptrs K n (array_to_list xs) l
    | POpened _ _ _ K => pctx_bptrs K n
    | PAsArray k _ w K => λ xs l bss, ⌜length xs = k⌝ ∗ pctx_bptrs K n (parray_set k w xs) l bss
    end%I.

  Lemma pctx_bptrs_ptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l bss :
    pctx_bptrs K n x l bss ⊢ pctx_ptrs K n x l.
  Proof.
    induction K in x, l, bss |- *; simpl; [by iIntros|by iApply IHK|..];
      try (by iApply IHK);
      try (destruct bss as [|[bkp bs] bss]; [by iIntros "[]"|];
        iIntros "(W & C & $ & $ & P)"; iSplitL "W C"; [iExists bkp, bs; by iFrame|by iApply IHK]);
      iIntros "[$ P]"; by iApply IHK.
  Qed.

  (** The evaluation of the place of the hole of [K], from that of its root [r]
      ([design_docs/place-expressions.md], §5.2): the loads of the pointer cells, and the
      metadata of the hole if it is on a tail path below the last pointer step ([pctx_ptail];
      [c]: the root is such a hole, of metadata [syn_pmeta x]), with the pointer cells at
      their bytes [bss]. *)
  Lemma pctx_bptrs_pe_wp {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n x (l: thin_ptr) bss r (b c: bool) (R: iProp Σ)
      (Φ: thin_ptr → ptr_meta → iProp Σ) :
    ↑naN ⊆ E → (b → pctx_ptail K c) → pe_nonval r → pctx_mok K c →
    pe_wp (pctx_mflag K b && c) E r (λ l0 pm0, ⌜l0 = l ∧ (c → pm0 = syn_pmeta x ∧ (pctx_fat K true = false → pm_valid pm0))⌝ ∗
      tail_vfacts c x l ∗ R) -∗
    pctx_bptrs K n x l bss -∗
    (∀ pm, ⌜b → pm = syn_pmeta (pctx_get K x)⌝ -∗ R -∗ pctx_bptrs K n x l bss -∗
      Φ (pctx_thin_ptr K n x l) pm) -∗
    pe_wp b E (pctx_place K r) Φ.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n' ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in x, l, bss, r, c, R |- *;
      intros HE Hb Hr Hmok; cbn [pctx_bptrs pctx_place pctx_thin_ptr pctx_get pctx_mflag pctx_ptail pctx_mokb pctx_fat andb] in *.
    - (* PHole *)
      iIntros "H Ptrs C". iApply (pe_wp_flag_eq (b && c)); [revert Hb; destruct b, c; naive_solver|].
      iApply (pe_wp_mono with "[Ptrs C] H"). iIntros (lr pmr) "[[-> %Hc] [_ R]]".
      iApply ("C" with "[%] R Ptrs"). intros Hb'. by destruct (Hc (Hb Hb')).
    - (* GPField *)
      destruct Hmok as [Hdc Hmok]. iIntros "H Ptrs C".
      iApply (IH _ _ _ _ _ R with "[H] Ptrs C"); [done|done|by case_match|done|].
      destruct (u && hnilb la && bool_decide (syn_kind 𝔄f = MKVtable)) eqn:Ht.
      + (* The tail of a trait-object kind, at the offset computed from the metadata. *)
        have ? := Hdc I. subst c.
        destruct (pctx_field_pm L u la x true (syn_pmeta x) (λ _, eq_refl)) as [_ H2].
        destruct u; [|done]. destruct la as [|? ? ? ?]; [|done].
        apply andb_prop in Ht as [_ Hk%bool_decide_eq_true].
        have Hks : syn_kind (gstructₛ L true (𝔄lb ++ [𝔄f])) = MKVtable.
        { cbn [syn_kind]. by rewrite fmap_app /= last_snoc. }
        cbn [pe_wp].
        iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite ?andb_true_r|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [#T R]]".
        destruct (Hc I) as [-> Hpv].
        iDestruct (tail_vfacts_field L true 𝔄lb 𝔄f [] +[] x true l with "T") as "Tf".
        iDestruct (tail_vfacts_vtable with "T") as "[#Vx %Hv]"; [done|].
        iDestruct (tail_step_tok E L 𝔄lb 𝔄f x l Hk Hv with "Vx") as "[$ (%a & %Ha & Tok)]".
        destruct Ha as (Ha0 & Har & Hoffset). iExists a. iSplit; [done|]. rewrite Hoffset. iFrame "Tok Tf R".
        iPureIntro. split; [done|]. intros _. cbn [andb] in H2.
        rewrite Hk in H2. split; [by apply H2|]. done.
      + (* A field at a static offset. *)
        cbn [pe_wp].
        iDestruct (pe_wp_flag_eq _ ((pctx_mflag K b && (u && hnilb la && c)) &&
          bool_decide ((if u && hnilb la then syn_kind 𝔄f else MKThin) ≠ MKThin)) with "H") as "H".
        { clear IH. destruct (pctx_mflag K b), c, (u && hnilb la); simpl;
            rewrite ?andb_true_r ?andb_false_r; try done; by rewrite bool_decide_false. }
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [#T R]]". iFrame "R".
        iDestruct (tail_vfacts_field L u 𝔄lb 𝔄f 𝔄la la x c l with "T") as "$".
        destruct (pctx_field_pm L u la x c pmr (λ h, proj1 (Hc h))) as [H1 H2]. iPureIntro. split.
        { intros Hm. apply H1. revert Hm. destruct (pctx_mflag K b); simpl; tauto. }
        split; [by rewrite (struct_goffset_field_static L u 𝔄lb 𝔄f 𝔄la la PMThin (syn_pmeta x))|].
        intros Hc'. split; [by apply H2|].
        intros Hf. destruct (if u && hnilb la then syn_kind 𝔄f else MKThin); [exact I| |];
          (refine (proj2 (Hc _) _); [revert Hc'; clear IH; destruct u, (hnilb la), c; naive_solver|];
           by rewrite Hf andb_false_r).
    - (* POwn *)
      destruct bss as [|[bkp bs] bss]; [by iIntros "_ []"|].
      iIntros "H (#W & Pt & %Hv & #Vp & Ptrs) C".
      iDestruct (ptr_vcell_atb_valid with "Pt") as %[_ Hpv].
      iApply (IH x.2 x.1.1 bss _ true (R ∗ ptr_vcell_atb bkp l x.1.1 (syn_pmeta x.2) bs)%I with "[H Pt] Ptrs [C]");
        [done|done|done|done|..].
      + rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[Pt] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        iApply (wp_wand with "[Pt]"); [iApply (wp_ptr_vcell_atb_load with "W Pt"); [done|apply syn_kind_pmeta]|].
        iIntros (v) "[-> Pt]". iExists x.1.1, (syn_pmeta x.2).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); first [by eapply syn_vbsize_tvalid, Hv|by eapply syn_vbsize_tvalid, (proj1 Hv)]|].
        iSplitR; [iPureIntro; split; [done|intros _; split; [done|intros _; exact Hpv]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); first [exact Hv|exact (proj1 Hv)]|by iFrame].
      + iIntros (pm Hpm) "[R Pt] Ptrs". iApply ("C" with "[//] R"). by iFrame "W Pt Ptrs Vp %".
    - (* PSum *)
      iIntros "H Ptrs C". iApply (IH with "[H] Ptrs C"); [done|done|done|done|].
      iApply (pe_wp_flag_eq false); [by destruct (pctx_mflag K b)|]. cbn [pe_wp andb].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]". pe_fin.
    - (* PUniq *)
      destruct bss as [|[bkp bs] bss]; [by iIntros "_ []"|].
      iIntros "H (#W & Pt & %Hv & #Vp & Ptrs) C".
      iDestruct (ptr_vcell_atb_valid with "Pt") as %[_ Hpv].
      iApply (IH (uniq_bor_current x) (uniq_bor_thin_ptr x) bss _ true
        (R ∗ ptr_vcell_atb bkp l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) bs)%I
        with "[H Pt] Ptrs [C]"); [done|done|done|done|..].
      + rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[Pt] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        iApply (wp_wand with "[Pt]"); [iApply (wp_ptr_vcell_atb_load with "W Pt"); [done|apply syn_kind_pmeta]|].
        iIntros (v) "[-> Pt]". iExists (uniq_bor_thin_ptr x), (syn_pmeta (uniq_bor_current x)).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        iSplitR; [iApply (vptr_ok_dok with "Vp"); first [by eapply syn_vbsize_tvalid, Hv|by eapply syn_vbsize_tvalid, (proj1 Hv)]|].
        iSplitR; [iPureIntro; split; [done|intros _; split; [done|intros _; exact Hpv]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); first [exact Hv|exact (proj1 Hv)]|by iFrame].
      + iIntros (pm Hpm) "[R Pt] Ptrs". iApply ("C" with "[//] R"). by iFrame "W Pt Ptrs Vp %".
    - (* PShr *)
      destruct bss as [|[bkp bs] bss]; [by iIntros "_ []"|].
      iIntros "H (#W & Pt & %Hv & #Vp & Ptrs) C".
      iDestruct (ptr_vcell_atb_valid with "Pt") as %[_ Hpv].
      iApply (IH x.2 x.1 bss _ true (R ∗ ptr_vcell_atb bkp l x.1 (syn_pmeta x.2) bs)%I with "[H Pt] Ptrs [C]");
        [done|done|done|done|..].
      + rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[Pt] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        iApply (wp_wand with "[Pt]"); [iApply (wp_ptr_vcell_atb_load with "W Pt"); [done|apply syn_kind_pmeta]|].
        iIntros (v) "[-> Pt]". iExists x.1, (syn_pmeta x.2).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        iSplitR; [iApply (vptr_ok_dok with "Vp"); first [by eapply syn_vbsize_tvalid, Hv|by eapply syn_vbsize_tvalid, (proj1 Hv)]|].
        iSplitR; [iPureIntro; split; [done|intros _; split; [done|intros _; exact Hpv]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); first [exact Hv|exact (proj1 Hv)]|by iFrame].
      + iIntros (pm Hpm) "[R Pt] Ptrs". iApply ("C" with "[//] R"). by iFrame "W Pt Ptrs Vp %".
    - (* PResUniq *)
      destruct bss as [|[bkp bs] bss]; [by iIntros "_ []"|].
      iIntros "H (#W & Pt & %Hv & #Vp & Ptrs) C".
      iDestruct (ptr_vcell_atb_valid with "Pt") as %[_ Hpv].
      iApply (IH (uniq_bor_current x) (uniq_bor_thin_ptr x) bss _ true
        (R ∗ ptr_vcell_atb bkp l (uniq_bor_thin_ptr x) (syn_pmeta (uniq_bor_current x)) bs)%I
        with "[H Pt] Ptrs [C]"); [done|done|done|done|..].
      + rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[Pt] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        iApply (wp_wand with "[Pt]"); [iApply (wp_ptr_vcell_atb_load with "W Pt"); [done|apply syn_kind_pmeta]|].
        iIntros (v) "[-> Pt]". iExists (uniq_bor_thin_ptr x), (syn_pmeta (uniq_bor_current x)).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        iSplitR; [iApply (vptr_ok_dok with "Vp"); first [by eapply syn_vbsize_tvalid, Hv|by eapply syn_vbsize_tvalid, (proj1 Hv)]|].
        iSplitR; [iPureIntro; split; [done|intros _; split; [done|intros _; exact Hpv]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); first [exact Hv|exact (proj1 Hv)]|by iFrame].
      + iIntros (pm Hpm) "[R Pt] Ptrs". iApply ("C" with "[//] R"). by iFrame "W Pt Ptrs Vp %".
    - (* PConcatL *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H (%Hp & Ptrs) C". iApply (IH _ _ _ _ c R with "[H] Ptrs [C]");
        [done|intros Hb'; apply (pctx_ptail_mono K false c); [done|by apply Hb]|done|done|..].
      + cbn [pe_wp]. iSplitR; [by iPureIntro|]. iApply (pe_wp_flag_eq (pctx_mflag K b && px_end px && c));
          [clear IH; destruct (pctx_mflag K b), (px_end px), c; naive_solver|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ R]]".
        rewrite /tail_vfacts bool_decide_false // andb_false_r. iFrame "R".
        destruct Hp as [Hok Hle]. iPureIntro. split; [done|].
        destruct c.
        * destruct (Hc I) as [-> Hv]. specialize (Hv eq_refl).
          split; [intros _; by exists (length x)|].
          split; [done|]. intros _. simpl. rewrite length_take_le //. split; [done|]. intros _.
          apply (pm_valid_len_le (length x)); [done|exact Hv].
        * destruct (pctx_mflag K b && px_end px) eqn:Hmx.
          { exfalso. apply andb_prop in Hmx as [Hm Hx].
            rewrite (pctx_mflag_mono K b Hm) Hx in He. by have := He eq_refl. }
          split; [by destruct (pctx_mflag K b)|]. split; [done|by intros []].
      + iIntros (pm Hpm) "R Ptrs". iApply ("C" with "[//] R"). by iFrame.
    - (* PConcatR *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H (%Hp & Ptrs) C". iApply (IH _ _ _ _ c R with "[H] Ptrs [C]");
        [done|intros Hb'; apply (pctx_ptail_mono K false c); [done|by apply Hb]|done|done|..].
      + cbn [pe_wp]. iSplitR; [by iPureIntro|]. destruct Hp as [Hok Hle].
        destruct c.
        * iApply (pe_wp_flag_eq ((pctx_mflag K b || px_end px) && true));
            [by destruct (pctx_mflag K b), (px_end px)|].
          iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ R]]".
        rewrite /tail_vfacts bool_decide_false // andb_false_r. iFrame "R".
          destruct (Hc I) as [-> Hv]. specialize (Hv eq_refl). iPureIntro. simpl.
          split; [done|]. split; [intros _; by exists (length x)|]. split; [done|].
          intros _. rewrite length_drop. split; [done|]. intros _.
          apply (pm_valid_len_le (length x)); [lia|exact Hv].
        * destruct (px_end px) eqn:Hend; [by have := He eq_refl|].
          iApply (pe_wp_flag_eq ((pctx_mflag K b || false) && false)); [by destruct (pctx_mflag K b)|].
          iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        rewrite /tail_vfacts bool_decide_false // andb_false_r. iFrame "R".
          iPureIntro. split; [done|]. split; [by destruct (pctx_mflag K b)|].
          split; [|by intros []].
          destruct pmr as [|nn|]; simpl;
            [rewrite (px_len_nend px 0 (length x) Hend)|rewrite (px_len_nend px nn (length x) Hend)
            |rewrite (px_len_nend px 0 (length x) Hend)]; done.
      + iIntros (pm Hpm) "R Ptrs". iApply ("C" with "[//] R"). by iFrame.
    - (* PElem *)
      iIntros "H (%Hp & Ptrs) C". iApply (IH with "[H] Ptrs [C]"); [done|done|done|done|..].
      + cbn [pe_wp]. iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]". pe_fin.
      + iIntros (pm Hpm) "R Ptrs". iApply ("C" with "[//] R"). by iFrame.
    - (* PAsSlice *)
      iIntros "H Ptrs C". iApply (IH _ _ _ _ true R with "[H] Ptrs C");
        [done|intros Hb'; apply (pctx_ptail_mono K false true); [done|by apply Hb]|done|done|].
      cbn [pe_wp]. iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
        rewrite /tail_vfacts bool_decide_false // andb_false_r. iFrame "R".
      iPureIntro. split; [done|]. intros _. rewrite /= length_array_to_list. split; [done|].
      intros _. by apply pm_valid_array_len.
    - (* PUnionF *)
      iIntros "H Ptrs C". iApply (IH with "[H] Ptrs C"); [done|done|done|done|].
      iApply (pe_wp_flag_eq false); [by destruct (pctx_mflag K b)|]. cbn [pe_wp andb].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]". pe_fin.
    - (* POpened *)
      iIntros "H Ptrs C". by iApply (IH with "H Ptrs C").
    - (* PAsArray *)
      iIntros "H (%Hp & Ptrs) C". iApply (IH with "[H] Ptrs [C]"); [done|done|done|done|..].
      + cbn [pe_wp]. iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]". pe_fin.
      + iIntros (pm Hpm) "R Ptrs". iApply ("C" with "[//] R"). by iFrame.
    - (* PSliceAt *)
      destruct Hmok as (Hc0 & Hend & Hcl & Hmok). subst c.
      iIntros "H ([%Hok %Hk] & Ptrs) C". iApply (IH with "[H] Ptrs [C]"); [done|done|done|done|..].
      + cbn [pe_wp]. iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite Hend|]. iSplitR; [by iPureIntro|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ R]]". destruct (Hc I) as [-> _].
        iSplit; [done|]. iSplit; [iPureIntro; by exists (length x)|]. pe_fin.
      + iIntros (pm Hpm) "R Ptrs". iApply ("C" with "[//] R"). iFrame. iPureIntro. by split.
  Qed.

  Lemma pctx_ptrs_bptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_ptrs K n x l ⊢ ∃ bss, pctx_bptrs K n x l bss.
  Proof.
    induction K in x, l |- *; simpl; [iIntros "_"; by iExists []|..];
      try (by iApply IHK);
      try (iIntros "((%bk & %bs & W & C) & % & #Vp & P)"; iDestruct (IHK with "P") as (bss) "P";
        iExists ((bk, bs) :: bss); by iFrame "∗#%");
      iIntros "[% P]"; iDestruct (IHK with "P") as (bss) "P"; iExists bss; by iFrame.
  Qed.

  (** The same with the pointer cells at any bytes. *)
  Lemma pctx_ptrs_pe_wp {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n x (l: thin_ptr) r (b c: bool) (R: iProp Σ)
      (Φ: thin_ptr → ptr_meta → iProp Σ) :
    ↑naN ⊆ E → (b → pctx_ptail K c) → pe_nonval r → pctx_mok K c →
    pe_wp (pctx_mflag K b && c) E r (λ l0 pm0, ⌜l0 = l ∧ (c → pm0 = syn_pmeta x ∧ (pctx_fat K true = false → pm_valid pm0))⌝ ∗
      tail_vfacts c x l ∗ R) -∗
    pctx_ptrs K n x l -∗
    (∀ pm, ⌜b → pm = syn_pmeta (pctx_get K x)⌝ -∗ R -∗ pctx_ptrs K n x l -∗
      Φ (pctx_thin_ptr K n x l) pm) -∗
    pe_wp b E (pctx_place K r) Φ.
  Proof.
    iIntros (????) "H Ptrs C". iDestruct (pctx_ptrs_bptrs with "Ptrs") as (bss) "Ptrs".
    iApply (pctx_bptrs_pe_wp with "H Ptrs"); [done..|].
    iIntros (pm) "Hpm R Ptrs". iApply ("C" with "Hpm R"). by iApply pctx_bptrs_ptrs.
  Qed.

  (** In a region, the pointer cells of the rest of a place are only pure facts, at any location. *)
  Lemma pctx_obgown_bptrs {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n0 n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    pctx_obgownb bk o v iv K n0 pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_in_region K → ∀ l', ⊢ pctx_bptrs K n x l' []⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, d, l, tπ |- *; simpl; try (iIntros; iPureIntro; done).
    - iIntros "(%a & %b & %c & %e & _ & _ & _ & Kf & _)". iDestruct (IHK with "Kf") as %H. iPureIntro. intros Hr l'. by iApply H.
    - rewrite /psum_proj_or. destruct (psum_proj _ x); [|by iIntros "[]"].
      iIntros "(%a & %b & %c & _ & _ & Kf)". iDestruct (IHK with "Kf") as %H. iPureIntro. intros Hr l'. by iApply H.
    - iIntros "[%Hp (%a & %b & _ & Kf & _)]". iDestruct (IHK with "Kf") as %H.
      iPureIntro. intros Hr l'. iSplit; [iPureIntro; naive_solver|]. by iApply H.
    - iIntros "[%Hp (%a & %b & _ & _ & _ & Kf)]". iDestruct (IHK with "Kf") as %H.
      iPureIntro. intros Hr l'. iSplit; [iPureIntro; naive_solver|]. by iApply H.
    - iIntros "[%Hl (%a & _ & Kf)]". iDestruct (IHK with "Kf") as %H.
      iPureIntro. intros Hr l'. iSplit; [done|]. by iApply H.
    - iIntros "(_ & Kf & _)". iDestruct (IHK with "Kf") as %H. iPureIntro. intros Hr l'. by iApply H.
    - rewrite /union_get. destruct (x.2 -!! _); [|by iIntros "[]"].
      iIntros "(_ & _ & %γ & %fbs & %tπs & _ & _ & _ & _ & _ & Kf)".
      iDestruct (IHK with "Kf") as %H. iPureIntro. intros Hr l'. by iApply H.
    - iIntros "[_ Kf]". iDestruct (IHK with "Kf") as %H. iPureIntro. intros Hr l'. by iApply H.
    - iIntros "[[%Hl %Hk0] Kf]". iDestruct (IHK with "Kf") as %H.
      iPureIntro. intros Hr l'. iSplit; [done|]. by iApply H.
    - iIntros "([%Hok %Hk] & %a & %b & _ & _ & _ & _ & Kf)". iDestruct (IHK with "Kf") as %H.
      iPureIntro. intros Hr l'. iSplit; [iPureIntro; by split|]. by iApply H.
  Qed.

  (** ** Facts on regions and on the values at which an access closes *)

  Lemma pctx_in_region_dlev {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_in_region K → pctx_dlev K = 0.
  Proof. induction K; simpl; try done; auto. Qed.
  Lemma pctx_in_region_depth {𝔅 𝔄} (K: pctx 𝔅 𝔄) d : pctx_in_region K → pctx_depth K d = d.
  Proof. induction K; simpl; try done; auto. Qed.
  Lemma pctx_in_region_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_in_region K → pctx_uend K = None.
  Proof. induction K; simpl; try done; auto. Qed.
  Lemma pctx_in_region_hmode {𝔅 𝔄} (K: pctx 𝔅 𝔄) m : pctx_in_region K → pctx_hmode K m = pctx_mode K m.
  Proof. induction K; simpl; try done; auto. Qed.
  Lemma pctx_in_region_kind {𝔅 𝔄} (K: pctx 𝔅 𝔄) m x :
    pctx_in_region K → pctx_kind K (Owned m) x = Owned (pctx_mode K m).
  Proof. intros H. rewrite pctx_kind_owned ?pctx_in_region_hmode //. by apply pctx_in_region_uend. Qed.

  Lemma pctx_thin_ptr_xset {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x ob l :
    pctx_thin_ptr K n (pctx_xset K x ob) l = pctx_thin_ptr K n x l.
  Proof.
    destruct ob as [fb|]; [|done]. rewrite /pctx_xset. generalize 0%nat as o.
    induction K in x, l |- *; intros o;
      [done|cbn [pctx_thin_ptr]; rewrite syn_pmeta_bset; cbn [pctx_bset]; rewrite papp_sepr /=; apply IHK|..];
      simpl; try done;
      first [apply IHK
        |(rewrite papp_sepr /=; apply IHK)
        |(rewrite /psum_proj_or; destruct (psum_proj _ x) eqn:Hy;
          [rewrite psum_proj_pinj; apply IHK|by rewrite Hy])
        |(rewrite uniq_bor_current_set uniq_bor_thin_ptr_set; apply IHK)
        |(px_len_fix; rewrite take_concat_bset; apply IHK)
        |(px_len_fix; rewrite drop_concat_bset; apply IHK)
        |(destruct x; [done|apply IHK])
        |(rewrite array_to_list_parray parray_to_list_set ?pctx_bset_length ?length_array_to_list //;
          apply IHK)
        |(rewrite /union_get; destruct (x.2 -!! _) eqn:Hy;
          [rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))); apply IHK|by rewrite Hy])
        |(case_decide; [rewrite parray_set_array_to_list; apply IHK|done])
        |(destruct (decide (px_len px 0 < length x));
          [rewrite nth_list_insert //; apply IHK|rewrite list_insert_ge //; by apply Nat.nlt_ge])].
  Qed.

  Lemma pctx_get_xset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ob : pctx_get K (pctx_xset K x ob) = pctx_get K x.
  Proof. destruct ob; [apply pctx_get_bset|done]. Qed.

  Lemma xset_own_noreg {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') (x: ~~(boxₛ 𝔄')) ob :
    pctx_in_region K = false → pctx_xset (GPOwn bo n K) x ob = ((x.1.1, x.1.2), pctx_xset K x.2 ob).
  Proof. intros H. destruct ob; simpl; [rewrite H|]; by destruct x as [[??]?]. Qed.

  Lemma xset_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') (x: ~~(uniq_borₛ 𝔄')) ob :
    @eq (~~(uniq_borₛ 𝔄')) (pctx_xset (PUniq κ K) x ob)
      (uniq_bor_set_current x (pctx_xset K (uniq_bor_current x) ob)).
  Proof. destruct ob; [reflexivity|]. cbn [pctx_xset]. by rewrite uniq_bor_set_current_id. Qed.

  Lemma xset_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la)
      (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) ob :
    pctx_xset (GPField L u lb K la) x ob =
      papp (Xl:=𝔄lb) (Yl:=𝔄 :: 𝔄la) (psepl x) (pctx_xset K (phd (psepr x)) ob -:: ptl (psepr x)).
  Proof.
    destruct ob; [done|]. simpl. destruct (psepr x) as [y0 xa] eqn:E. by rewrite -E psep_app.
  Qed.

  Lemma xset_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) x y ob :
    psum_proj i x = Some y →
    psum_proj i (pctx_xset (PSum EL tyl i w K) x ob) = Some (pctx_xset K y ob).
  Proof. intros Hy. destruct ob; simpl; [by rewrite Hy psum_proj_pinj|done]. Qed.

  Lemma xset_union {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) x y ob :
    pctx_in_region K = false → x.2 -!! i = Some y →
    pctx_xset (PUnionF UL tyl os i w K) x ob = union_put i x (pctx_xset K y ob).
  Proof.
    intros HK Hy. rewrite /union_put. destruct ob; simpl; [by rewrite Hy HK|].
    rewrite -Hy (pset_lookup_id (F:=λ 𝔄, option (~~𝔄))). by destruct x.
  Qed.

  (** ** The hole of an access at its byte tree

      In [Owned] mode the hole is at its byte tree [tπh] ([ltype_obown]); in [Uniq] mode (the
      whole referent of a unique borrow) it is the referent, whose tree is held by the
      enclosing borrow node. *)
  Definition hole_bown (bk: bkend) (o v iv: bool) {𝔅} (lt: lty 𝔅) (k: bor_kind) (p: lpat) (r: prfn 𝔅)
      (tπh: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match k with
    | Owned m => ltype_obownb bk o false v iv lt m p r tπh d g tid l
    | Uniq _ _ => ltype_own_ogcp o false v iv lt k p r d g tid l
    end.

  (** The exclusive bytes of the hole are seen by the frame: a field step of an unfolded union
      on the path has the hole in its region ([pctx_excl] at that step). *)
  Fixpoint pctx_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => false
    | PUnionF _ _ _ _ _ K => pctx_in_region K || pctx_xseen K
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PElem _ K | PSliceAt _ _ _ K | PConcatL K _ _ | PConcatR _ K _
    | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K | PUniq _ K | PShr _ K | PResUniq _ K =>
        pctx_xseen K
    end.

  (** The top-level shape of the value of a sum or union place: the node of [SumLty i] is
      [False] at a value of another variant, that of a union at a value whose valid entries are
      not those of the place ([ltype_obownb_topin]). *)
  Definition lty_topin {𝔄} (lt: lty 𝔄) : ~~𝔄 → Prop :=
    match lt in lty 𝔄 return ~~𝔄 → Prop with
    | SumLty _ _ i _ => λ y, is_Some (psum_proj i y)
    | UnionLty _ _ lts => λ y, upat_p y.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) lts
    | _ => λ _, True
    end.

  Lemma ltype_obownb_topin {𝔄} bk o c v iv (lt: lty 𝔄) m p y ζm q tπ d g tid l :
    ltype_obownb bk o c v iv lt m p (lty_rfn lt y ζm q) tπ d g tid l ⊢ ⌜lty_topin lt y⌝.
  Proof.
    destruct lt; cbn [lty_topin]; try by iIntros "_".
    all: cbn [ltype_obownb lty_rfn].
    - destruct (psum_proj i y) eqn:Hy; [by iIntros "_"|]. rewrite /sum_bnodeb /prfn_dummy. by iIntros "[]".
    - case_decide; [by iIntros "_"|]. rewrite /prfn_dummy. by iIntros "[]".
  Qed.

  (** The condition on the exclusive bytes of a new hole [lt'] of [K] at the refinement [r']:
      those of the old one [lt] at its refinement [r], at the length at which the frame sees the
      hole ([pctx_hlen]), if the frame sees them. *)
  Definition hole_rxok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (r: prfn 𝔅) (lt': lty 𝔅) (r': prfn 𝔅) : Prop :=
    pctx_xseen K → slty_vexcl (pctx_hlen K) lt' r' = slty_vexcl (pctx_hlen K) lt r.

  (** The old hole is well formed at some position. *)
  Definition lty_wfs {𝔅} (lt: lty 𝔅) : Prop := ∃ s, lty_wfg s lt.

  Lemma lty_wfs_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) : lty_wfg s (pctx_plug K lt) → lty_wfs lt.
  Proof. intros H. exists (pctx_gpos K s). by apply lty_wfg_plug. Qed.

  (** The same at the refinements of the values [y] and [y'] of the old and the new hole
      related by [R], at which the old hole may be owned ([lty_topin]), for a well-formed old
      hole ([lty_wfs]). *)
  Definition hole_xok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (R: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    pctx_xseen K → lty_wfs lt → ∀ y y' ζm q, R y y' → lty_topin lt y →
      slty_vexcl (pctx_hlen K) lt' (lty_rfn lt' y' ζm q) = slty_vexcl (pctx_hlen K) lt (lty_rfn lt y ζm q).

  Lemma hole_xok_rxok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R y y' ζm q :
    hole_xok K lt lt' R → lty_wfs lt → R y y' → lty_topin lt y →
    hole_rxok K lt (lty_rfn lt y ζm q) lt' (lty_rfn lt' y' ζm q).
  Proof. intros H Hw HR Ht Hs. by apply H. Qed.

  Lemma hole_xok_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (R R': ~~𝔅 → ~~𝔅 → Prop) :
    (∀ y y', R' y y' → R y y') → hole_xok K lt lt' R → hole_xok K lt lt' R'.
  Proof. intros HR H Hs Hw y y' ζm q ?. apply H; [done|done|]. by apply HR. Qed.

  (** Without enums at any variant, the static exclusive bytes decide. *)
  Lemma hole_rxok_of_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) r r' :
    lty_sumany_free lt → lty_sumany_free lt' → lty_xexcl lt' = lty_xexcl lt → hole_rxok K lt r lt' r'.
  Proof.
    intros Hf Hf' H _. rewrite !slty_vexcl_static //. exact (f_equal (λ X, X (pctx_hlen K)) H).
  Qed.

  Lemma hole_xok_of_eq {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R :
    lty_sumany_free lt → lty_sumany_free lt' → lty_xexcl lt' = lty_xexcl lt → hole_xok K lt lt' R.
  Proof. intros Hf Hf' H Hs _ y y' ζm q _ _. by apply hole_rxok_of_eq. Qed.

  (** Places without exclusive bytes at any length. *)
  Lemma hole_rxok_of_nil {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) r r' :
    (∀ m, slty_excl m lt = []) → (∀ m, slty_excl m lt' = []) → hole_rxok K lt r lt' r'.
  Proof. intros H H' _. by rewrite !slty_vexcl_nil. Qed.

  Lemma hole_xok_of_nil {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R :
    (∀ m, slty_excl m lt = []) → (∀ m, slty_excl m lt' = []) → hole_xok K lt lt' R.
  Proof. intros H H' Hs _ y y' ζm q _ _. by apply hole_rxok_of_nil. Qed.

  Lemma hole_xok_of_xnil {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R :
    lty_xexcl lt = (λ _, []) → lty_xexcl lt' = (λ _, []) → hole_xok K lt lt' R.
  Proof. intros H H'. apply hole_xok_of_nil=> m; [exact (equal_f H m)|exact (equal_f H' m)]. Qed.

  (** A frame that does not see the hole. *)
  Lemma hole_xok_unseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R :
    pctx_xseen K = false → hole_xok K lt lt' R.
  Proof. intros H Hs. by rewrite H in Hs. Qed.

  (** Below a union step, the length of the hole does not depend on the length of the root. *)
  Lemma pctx_xseen_shlen {𝔅 𝔄} (K: pctx 𝔅 𝔄) m :
    pctx_xseen K → pctx_shlen m K = pctx_hlen K.
  Proof.
    rewrite /pctx_hlen. induction K in m |- *; cbn [pctx_xseen pctx_shlen]; intros H; try done;
      (transitivity (pctx_shlen None K); [by apply IHK|symmetry; by apply IHK]).
  Qed.

  Lemma pctx_sexcl_noreg {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) Xh Xh' :
    pctx_in_region K = false → pctx_sexcl mx K Xh = pctx_sexcl mx K Xh'.
  Proof.
    induction K in mx |- *; simpl; intros H; try done; try (by rewrite IHK);
      destruct mx; by rewrite IHK.
  Qed.

  Lemma pctx_excl_noreg {𝔅 𝔄} (K: pctx 𝔅 𝔄) Xh Xh' :
    pctx_in_region K = false → pctx_excl K Xh = pctx_excl K Xh'.
  Proof. apply pctx_sexcl_noreg. Qed.

  Lemma pctx_svexcl_noreg {𝔅 𝔄} mx (K: pctx 𝔅 𝔄) x ζm q Xh Xh' :
    pctx_in_region K = false → pctx_svexcl mx K x ζm q Xh = pctx_svexcl mx K x ζm q Xh'.
  Proof.
    induction K in mx, x, q |- *; cbn [pctx_svexcl pctx_in_region]; intros H; try done; try (by rewrite IHK);
      try (destruct mx; by rewrite IHK).
    - destruct (psum_proj i x); [|done]. by rewrite IHK.
    - destruct (x.2 -!! i); [|done]. by rewrite IHK.
  Qed.

  Lemma pctx_vexcl_noreg {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q Xh Xh' :
    pctx_in_region K = false → pctx_vexcl K x ζm q Xh = pctx_vexcl K x ζm q Xh'.
  Proof. apply pctx_svexcl_noreg. Qed.

  (** A frame that does not see the exclusive bytes of the hole is at any of them. *)
  Lemma pctx_obgownb_xh {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh Xh' bkh
      tπ d g tid l :
    pctx_xseen K = false →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊣⊢
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh' bkh tπ d g tid l.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; cbn [pctx_obgownb pctx_xseen]; intros Hx;
      try done; try (by setoid_rewrite IHK).
    - destruct (psum_proj i x); [|done]. by setoid_rewrite IHK.
    - apply orb_false_iff in Hx as [Hr Hx]. destruct (x.2 -!! i) as [y|]; [|done].
      rewrite /uf_vexcl (pctx_vexcl_noreg K y ζm _ Xh Xh' Hr). by setoid_rewrite IHK.
  Qed.

  (** A frame uses the exclusive bytes of the hole at the length at which it sees the hole
      ([pctx_hlen]) only. *)
  Lemma pctx_obgownb_xh_hlen {𝔅 𝔄} (K: pctx 𝔅 𝔄) Xh Xh' :
    (pctx_xseen K → Xh (pctx_hlen K) = Xh' (pctx_hlen K)) →
    ∀ (iv o v: bool) bk n pm m x ζm q r tπh bkh tπ d g tid l,
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊣⊢
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh' bkh tπ d g tid l.
  Proof.
    induction K; intros Hx iv' o' v' bk' n' pm' m' x' ζm' q' r' tπh' bkh' tπ' d' g' tid' l';
      cbn [pctx_obgownb]; try done.
    all: try (have IH : pctx_xseen K → Xh (pctx_hlen K) = Xh' (pctx_hlen K) by
      (intros H; move: (Hx H); cbn [pctx_hlen pctx_shlen]; rewrite ?(pctx_xseen_shlen K _ H); done)).
    all: try (by setoid_rewrite (IHK IH)).
    - destruct (psum_proj _ _); [|done]. by setoid_rewrite (IHK IH).
    - have IH : pctx_xseen K → Xh (pctx_hlen K) = Xh' (pctx_hlen K).
      { intros H. apply Hx. cbn [pctx_xseen]. apply orb_True. by right. }
      destruct (x'.2 -!! _) as [y|]; [|done].
      have Hex : uf_vexcl os i K x'.2 y ζm' q' Xh = uf_vexcl os i K x'.2 y ζm' q' Xh'.
      { rewrite /uf_vexcl. f_equal. destruct (pctx_in_region K) eqn:Hr; [|by apply pctx_vexcl_noreg].
        apply pctx_svexcl_ext. apply Hx. cbn [pctx_xseen]. apply orb_True. left. by rewrite Hr. }
      rewrite Hex. by setoid_rewrite (IHK IH).
  Qed.

  Lemma pctx_obgownb_xok {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh
      (lt lt': lty 𝔅) rh rh' bkh tπ d g tid l :
    hole_rxok K lt rh lt' rh' →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (lty_vxexcl lt rh) bkh tπ d g tid l ⊣⊢
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh (lty_vxexcl lt' rh') bkh tπ d g tid l.
  Proof. intros Hx. apply pctx_obgownb_xh_hlen. intros H. symmetry. by apply Hx. Qed.

  (** The modes of an access: shared ([xb = false]) or exclusive ([xb = true],
      [typing/pctx_xacc.v]). If the frame sees the exclusive bytes of the hole ([pctx_xseen K]),
      an exclusive access is to a sized hole that owns its bytes ([lty_forget], [pat_tok]) or
      to an exclusive leaf ([lty_xleaf], sized there: [ltype_obownb_xleaf_sized]), below
      unions without valid siblings of the field of the hole ([PctxUExcl K]), and its new hole
      owns its bytes or is an exclusive leaf; a shared access keeps the exclusive bytes of the
      hole at the refinements of the old and the new hole ([hole_rxok]). The hole of an
      exclusive access is at the backend [[]] ([hole_bk]). *)
  Definition hole_xpre (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (p: lpat) : Prop :=
    xb → pctx_xseen K → PctxUExcl K ∧ (lty_sized lt ∧ lty_forget lt ∧ pat_tok p ∨ lty_xleaf lt p).

  Definition hole_xcond (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (r: prfn 𝔅) (lt': lty 𝔅) (r': prfn 𝔅)
      (p': lpat) : Prop :=
    if xb then pctx_xseen K → lty_forget lt' ∧ pat_tok p' ∨ lty_xleaf lt' p' else hole_rxok K lt r lt' r'.

  (** A step that keeps the unions that see the hole and the length at which they see it. *)
  Lemma hole_xcond_step (xb: bool) {𝔅 𝔄 𝔄'} (K: pctx 𝔅 𝔄) (K': pctx 𝔅 𝔄') (lt lt': lty 𝔅) r r' p' :
    pctx_xseen K' = pctx_xseen K → (∃ m, pctx_hlen K' = pctx_shlen m K) →
    hole_xcond xb K' lt r lt' r' p' → hole_xcond xb K lt r lt' r' p'.
  Proof.
    intros Hs [mm Hl]. rewrite /hole_xcond /hole_rxok Hs. destruct xb; [done|].
    intros H Hx. rewrite -(pctx_xseen_shlen K mm Hx) -Hl. by apply H.
  Qed.

  (** In a region, a frame that does not see the exclusive bytes of the hole has no union
      step: the hole is at the backend of the root. *)
  Lemma pctx_obgownb_xunseen {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_in_region K →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜pctx_xseen K = false → bkh = bk⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl; intros Hreg; try done.
    - iIntros ([_ ?]). done.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)". by iApply IHK.
    - iIntros "(% & % & % & _ & A & _)". by iApply IHK.
    - iIntros "(% & % & % & _ & _ & _ & A)". by iApply IHK.
    - iIntros "(% & % & _ & A)". by iApply IHK.
    - iIntros "(% & A & _)". by iApply IHK.
    - iIntros "_ !%". intros Hx. apply orb_false_iff in Hx as [Hr _]. by rewrite Hr in Hreg.
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(% & A)". by iApply IHK.
    - iIntros "(% & % & % & % & % & % & _ & A)". by iApply IHK.
  Qed.

  Lemma pctx_hfat_region_false {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_in_region K → pctx_hfat K false = false.
  Proof. induction K; simpl; try done; by rewrite andb_false_r. Qed.

  (** A hole whose exclusive bytes the frame sees is in the field of a union: not at a fat
      position. *)
  Lemma pctx_xseen_hfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) v : pctx_in_region K → pctx_xseen K → pctx_hfat K v = false.
  Proof.
    induction K in v |- *; simpl; intros Hr Hx; try done; try by apply IHK.
    by apply pctx_hfat_region_false.
  Qed.

  (** A hole at a fat position is at the backend of the root (at a fat position) or at [[]]:
      the fields of unfolded unions are not at fat positions. *)
  Lemma pctx_obgownb_hfat {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_hfat K v → bkh = [] ∨ (bkh = bk ∧ v = true)⌝.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; cbn [pctx_obgownb pctx_hfat].
    - iIntros "[_ ->]". iPureIntro. intros Hv. right. by destruct v.
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      rewrite (andb_fat_comm u (hnilb la) v). intros Hf. destruct (Hk Hf) as [?|[? Hv]]; [by left|right].
      split; [done|]. by apply andb_prop in Hv as [[? _]%andb_prop _].
    - iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. left. by destruct (Hk Hf) as [?|[? _]].
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)".
      iDestruct (IHK with "A") as %Hk. iPureIntro. intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(% & % & % & _ & A & _)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - iIntros "(% & % & % & _ & _ & _ & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - iIntros "(% & % & _ & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - iIntros "(% & A & _)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - destruct (x.2 -!! i) eqn:Hy; [|by iIntros "[]"].
      iIntros "(_ & _ & %γ & % & % & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(% & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
    - iIntros "(% & % & % & % & % & % & _ & A)". iDestruct (IHK with "A") as %Hk. iPureIntro.
      intros Hf. by destruct (Hk Hf) as [?|[_ ?]]; [left|].
  Qed.

  (** The backend [bkh] of a hole at the flag [vh] of a fat position, in an access of mode [xb]:
      well-formed, and [[]] at a fat position and in an exclusive access. *)
  Definition hole_bk (xb vh: bool) (bkh: bkend) : iProp Σ := ⌜vh → bkh = []⌝ ∗ ⌜xb → bkh = []⌝ ∗ bk_wf bkh.
  Global Instance hole_bk_persistent xb vh bkh : Persistent (hole_bk xb vh bkh).
  Proof. apply _. Qed.

  (** The backend of the hole is well-formed if that of the root is. *)
  Lemma pctx_obgownb_bkwf {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh
      tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ □ (bk_wf bk -∗ bk_wf bkh).
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, tπ, d, l |- *; simpl.
    - iIntros "[_ ->] !> $".
    - iIntros "(% & % & % & % & _ & _ & _ & A & _)". by iApply IHK.
    - iIntros "(% & _ & _ & _ & _ & _ & _ & _ & _ & A)". iDestruct (IHK with "A") as "#W".
      iIntros "!> _". by iApply "W".
    - destruct (psum_proj i x); [|by iIntros "[]"]. iIntros "(% & % & % & _ & _ & A)". by iApply IHK.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(% & % & % & _ & A & _)". by iApply IHK.
    - iIntros "(% & % & % & _ & _ & _ & A)". by iApply IHK.
    - iIntros "(% & % & _ & A)". by iApply IHK.
    - iIntros "(% & A & _)". by iApply IHK.
    - destruct (x.2 -!! i) eqn:Hy; [|by iIntros "[]"].
      iIntros "(_ & _ & %γ & % & % & _ & %Hγ & #Sto & _ & _ & A)". iDestruct (IHK with "A") as "#W".
      iIntros "!> #Wf". iApply "W". simpl. by iFrame "Sto Wf".
    - iIntros "(_ & A)". by iApply IHK.
    - iIntros "(% & A)". by iApply IHK.
    - iIntros "(% & % & % & % & % & % & _ & A)". by iApply IHK.
  Qed.

  (** The condition on the new hole of [K]: in [Owned] mode, [hole_cond] (keep the recorded
      bytes, [ob = None], or write the bytes [fb], [ob = Some fb]) and [hole_ucond K] (the
      unions of the path have no valid siblings of the hole's field, [PctxUExcl K], or the bytes
      and masks are kept); none in [Uniq] mode. *)
  Definition hole_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) (k: bor_kind) (ob: option (list fbyte)) (r r': prfn 𝔅)
      (tπh tπh': proph btree) : Prop :=
    match k with
    | Owned _ => hole_cond ob r r' tπh tπh' ∧ hole_ucond K ob r r' tπh tπh'
    | Uniq _ _ => True
    end.

  (** From the context of a step to the context below it. *)
  Lemma hole_ok_step {𝔅 𝔄 𝔄'} (K: pctx 𝔅 𝔄) (K': pctx 𝔅 𝔄') k ob r r' tπh tπh' :
    (PctxUExcl K' → PctxUExcl K) → hole_ok K' k ob r r' tπh tπh' → hole_ok K k ob r r' tπh tπh'.
  Proof.
    destruct k; [|done]. intros HK [Hc [Hu|Hu]]; (split; [done|]); [left; by apply HK|by right].
  Qed.

  Lemma hole_ok_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) k (r: prfn 𝔅) tπ : hole_ok K k None r r tπ tπ.
  Proof.
    destruct k; [|done]. split; [apply hole_cond_same|apply hole_ucond_same].
  Qed.

  (** The bytes and the marks of the new root tree: those of the old one with the bytes and
      the marks of the new hole at its offset in a region; otherwise unchanged. *)
  Definition pctx_rbytes {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (tπh' tπ tπ': proph btree) : Prop :=
    (∀ π, bt_bytes (tπ' π) = if pctx_in_region K then
      list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π)) else bt_bytes (tπ π)) ∧
    pctx_rmarks K x tπh' tπ tπ'.

  Lemma pctx_rbytes_noreg {𝔅 𝔄} (K: pctx 𝔅 𝔄) x tπh' tπ tπ' :
    pctx_in_region K = false → pctx_rbytes K x tπh' tπ tπ' ↔
      (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)) ∧ (∀ π, bt_marks (tπ' π) = bt_marks (tπ π)).
  Proof. intros H. by rewrite /pctx_rbytes /pctx_rmarks H. Qed.

  (** The same for a change of the hole at a given condition ([hole_cond]), from the bytes and
      marks of the new root tree ([pctx_rbytes]). *)
  Lemma bpins_hole_cond {𝔅 𝔄} (K: pctx 𝔅 𝔄) (y: ~~𝔄) ζm q0 pm bs bs' ob (r r': prfn 𝔅)
      tπh tπh' tπ' tπ'' :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = pm → prfn_pmeta r' = pm →
    hole_cond ob r r' tπh tπh' →
    (∀ π, bt_bytes (tπ' π) = prfn_breg (pctx_rfn K y ζm q0 r) bs π) →
    (∀ π, bmark_ok (bt_marks (tπ' π)) bs) →
    pctx_mplug K y ζm q0 r pm (length bs) tπh →
    (pctx_in_region K → ∀ π, pctx_hole_offset K y + length (bt_bytes (tπh π)) ≤ length (bt_bytes (tπ' π)) ∧
      list_inserts (pctx_hole_offset K y) (bt_bytes (tπh π)) (bt_bytes (tπ' π)) = bt_bytes (tπ' π)) →
    (pctx_in_region K → ∀ π,
      list_inserts (pctx_hole_offset K y) (pctx_rmk K (bt_marks (tπh π))) (bt_marks (tπ' π)) = bt_marks (tπ' π)) →
    pctx_rbytes K y tπh' tπ' tπ'' →
    bs' = (if pctx_in_region K then
        (match ob with Some fb => list_inserts (pctx_hole_offset K y) fb bs | None => bs end) else bs) →
    (∀ π, bt_bytes (tπ'' π) = prfn_breg (pctx_rfn K (pctx_xset K y ob) ζm q0 r') bs' π) ∧
    (∀ π, bmark_ok (bt_marks (tπ'' π)) bs') ∧
    pctx_mplug K (pctx_xset K y ob) ζm q0 r' pm (length bs') tπh'.
  Proof.
    intros Hsw Htm Hpr Hpr' [[Hc|[-> [Hb Hm]]] Hrp] Hpin Hpin2 Hmp Hself Hmself [Hk Hkm] Ex3.
    { by apply (bpins_change K y ζm q0 pm bs bs' ob r r' tπh tπh' tπ' tπ''). }
    have -> : bs' = bs by rewrite Ex3; destruct (pctx_in_region K).
    have Hlt0 : ∀ π, length (bt_bytes (tπ' π)) = length bs by intros π; rewrite Hpin prfn_breg_length.
    have Hk' : ∀ π, bt_bytes (tπ'' π) = bt_bytes (tπ' π).
    { intros π. rewrite (Hk π). destruct (pctx_in_region K) eqn:Hreg; [|done].
      rewrite (Hb π). by apply Hself. }
    have Hm3 := pctx_mplug_same' K y ζm q0 r r' pm (length bs) tπh tπh' Hsw Htm Hpr Hpr' Hb Hm Hmp.
    split; [|split; [|exact Hm3]].
    - intros π. cbn [pctx_xset]. rewrite (Hk' π) (Hpin π) /prfn_breg. cbv beta.
      by rewrite (pctx_mplug_same K _ _ _ r r' pm _ tπh).
    - intros π. rewrite (Hkm π). destruct (pctx_in_region K) eqn:Hreg; [|apply Hpin2].
      destruct (Hself I π) as [Hs1 Hs2].
      apply (bmark_change (pctx_hole_offset K y) None bs (bt_bytes (tπ' π))
        (prfn_bmask (pctx_rfn K y ζm q0 r) (length bs) π) (bt_marks (tπ' π))
        (bt_bytes (tπh π)) (prfn_bmask r (length (bt_bytes (tπh π))) π) (pctx_rmk K (bt_marks (tπh π)))
        (pctx_rmk K (bt_marks (tπh' π)))).
      + by rewrite (Hpin π).
      + apply Hpin2.
      + by rewrite length_prfn_bmask.
      + by rewrite length_bt_marks Hlt0.
      + rewrite -(Hlt0 π). lia.
      + done.
      + by rewrite -(Hmp (Is_true_eq_left _ Hreg) π r).
      + by apply Hmself.
      + by rewrite length_prfn_bmask.
      + by rewrite length_pctx_rmk length_bt_marks.
      + by rewrite length_pctx_rmk length_bt_marks Hb.
      + done.
      + apply pctx_rmk_rpin, Hrp.
  Qed.


  (** ** The agreement of the records above the hole

      The records above the hole (the bytes of the boxes and the chunks of the unions up to
      the nearest pointer, [pctx_bset]) agree with the bytes [B] of a hole tree without byte
      prophecies: writing [B] changes nothing, and writing [fb] at an offset of the hole is
      writing [B] with [fb] at that offset ([pctx_obgown_agree]). *)
  Definition pctx_bagree {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (B: list fbyte) : Prop :=
    pctx_bset K x 0 B = x ∧ (∀ o fb, o + length fb ≤ length B →
      pctx_bset K x o fb = pctx_bset K x 0 (list_inserts o fb B)) ∧
    ∀ fb'', pctx_bget K (length B) x = Some fb'' → fb'' = B.
  Definition hole_bagree {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (r: prfn 𝔅) (tπh: proph btree) : Prop :=
    (∀ k π, prfn_bmask r k π = replicate k None) → ∀ B, (∀ π, bt_bytes (tπh π) = B) →
      pctx_bagree K x B.

  (** The marks of the hole as the region root of the hole sees them ([pctx_rmk] of the steps
      below that root), along the path of [pctx_bget]. *)
  Fixpoint pctx_bmk {𝔅 𝔄} (K: pctx 𝔅 𝔄) (mk: list (option fbyte)) : list (option fbyte) :=
    match K with
    | GPOwn _ _ K => if pctx_in_region K then pctx_rmk K mk else pctx_bmk K mk
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | PResUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | POpened _ _ _ K
    | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_bmk K mk
    | _ => mk
    end.

  (** The bytes of the hole are the bytes recorded for it at its region root ([pctx_bget])
      overlaid with its mask, and the marks of the hole agree with the recorded bytes. *)
  Definition hole_breg {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (r: prfn 𝔅) (tπh: proph btree) : Prop :=
    ∀ n fb π, length (bt_bytes (tπh π)) = n → pctx_bget K n x = Some fb →
      bt_bytes (tπh π) = prfn_breg r fb π ∧ bmark_ok (pctx_bmk K (bt_marks (tπh π))) fb.

  Definition hole_agree {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (r: prfn 𝔅) (tπh: proph btree) : Prop :=
    hole_bagree K x r tπh ∧ hole_breg K x r tπh.

  Lemma pctx_bget_reg {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x : pctx_in_region K → pctx_bget K n x = None.
  Proof. revert x. induction K; intros x H; simpl in *; try done; by apply IHK. Qed.

  Lemma list_slice_bover o n M B :
    list_slice o n (bover M B) = bover (list_slice o n M) (list_slice o n B).
  Proof.
    apply list_eq=> i. rewrite lookup_list_slice !lookup_bover !lookup_list_slice.
    by destruct (decide (i < n)).
  Qed.

  Lemma hole_agree_hole {𝔅} (x: ~~𝔅) r tπh : hole_agree PHole x r tπh.
  Proof. split; [intros _ B _; by split_and!|]. by intros ????. Qed.

  (** At the whole referent of a unique borrow nothing is recorded above the hole. *)
  Lemma pctx_bset_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ x o fb : pctx_uend K = Some κ → pctx_bset K x o fb = x.
  Proof.
    have Hr : ∀ 𝔅' 𝔄' (K': pctx 𝔅' 𝔄'), pctx_uend K' = Some κ → pctx_in_region K' = false.
    { intros ?? K' Hu. destruct (pctx_in_region K') eqn:E; [|done].
      rewrite pctx_in_region_uend in Hu; [done|by rewrite E]. }
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in x |- *; cbn [pctx_uend pctx_bset]; intros Hu; try done.
    - rewrite IH //. have -> : phd (psepr x) -:: ptl (psepr x) = psepr x by destruct (psepr x).
      apply psep_app.
    - rewrite (Hr _ _ K) // IH //. by destruct x as [[??]?].
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|done]. rewrite IH //. by rewrite (psum_proj_Some _ _ _ Hy).
    - have H : pctx_bset K (uniq_bor_current x) o fb = uniq_bor_current x.
      { destruct K; [done|(apply IH; exact Hu)..]. }
      rewrite H. apply uniq_bor_set_current_id.
    - rewrite IH //. apply uniq_bor_set_current_id.
    - rewrite IH //. apply take_drop.
    - rewrite IH //. apply take_drop.
    - destruct x; [done|]. by rewrite IH.
    - rewrite IH //. apply parray_set_to_list.
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|done]. rewrite (Hr _ _ K) // IH //.
      rewrite -Hy pset_lookup_id. by destruct x.
    - by apply IH.
    - case_decide as Hl; [|done]. rewrite IH //. by rewrite array_to_list_parray parray_to_list_set.
    - rewrite IH //. destruct (decide (px_len pxS 0 < length x)).
      + by apply list_insert_nth_id.
      + apply list_insert_ge. by apply Nat.nlt_ge.
  Qed.

  Lemma pctx_bget_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x : pctx_uend K = Some κ → pctx_bget K n x = None.
  Proof.
    have Hr : ∀ 𝔅' 𝔄' (K': pctx 𝔅' 𝔄'), pctx_uend K' = Some κ → pctx_in_region K' = false.
    { intros ?? K' Hu. destruct (pctx_in_region K') eqn:E; [|done].
      rewrite pctx_in_region_uend in Hu; [done|by rewrite E]. }
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ' K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in x |- *; cbn [pctx_uend pctx_bget]; intros Hu; try done;
      try by apply IH.
    - rewrite (Hr _ _ K) //. by apply IH.
    - destruct K; [done|(apply IH; exact Hu)..].
  Qed.

  Lemma pctx_bagree_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ x B : pctx_uend K = Some κ → pctx_bagree K x B.
  Proof.
    intros Hu. split_and!; [by eapply pctx_bset_uend| |by rewrite (pctx_bget_uend K κ)].
    intros. by rewrite !(pctx_bset_uend K κ).
  Qed.

  Lemma hole_agree_own_noreg {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') (x: ~~(boxₛ 𝔄')) r tπh :
    pctx_in_region K = false → hole_agree K x.2 r tπh → hole_agree (GPOwn bo n K) x r tπh.
  Proof.
    intros Hreg [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. destruct x as [[l bs] y]. cbn [pctx_bget pctx_bmk snd] in Hg0 |- *.
      rewrite Hreg in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). destruct x as [[l bs] y].
    rewrite /pctx_bagree in H1 H2 H3 |- *. cbn [pctx_bset pctx_bget fst snd] in *. rewrite Hreg H1.
    split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_sum {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) x y r tπh :
    psum_proj i x = Some y → hole_agree K y r tπh → hole_agree (PSum EL tyl i w K) x r tπh.
  Proof.
    intros Hy [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *.
      rewrite (psum_proj_Some _ _ _ Hy) psum_proj_or_pinj in Hg0. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite Hy H1. split_and!.
    - by rewrite (psum_proj_Some _ _ _ Hy).
    - intros o fb Hb. by rewrite H2.
    - intros fb'' Hg. apply H3. by rewrite -Hg (psum_proj_Some _ _ _ Hy) psum_proj_or_pinj.
  Qed.

  Lemma hole_agree_union_noreg {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) x y r tπh :
    pctx_in_region K = false → x.2 -!! i = Some y → hole_agree K y r tπh →
    hole_agree (PUnionF UL tyl os i w K) x r tπh.
  Proof.
    intros Hreg Hy [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *.
      rewrite (union_get_Some i x y w Hy) in Hg0. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite Hy Hreg H1. split_and!.
    - rewrite -Hy pset_lookup_id; by destruct x.
    - intros o fb Hb. by rewrite H2.
    - intros fb'' Hg. apply H3. by rewrite -Hg (union_get_Some i x y w Hy).
  Qed.

  Lemma hole_agree_uniq {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') x r tπh :
    hole_agree K (uniq_bor_current x) r tπh → hole_agree (PUniq κ K) x r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree. cbn [pctx_bset pctx_bget].
    rewrite H1 uniq_bor_set_current_id. split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la)
      (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) r tπh :
    hole_agree K (phd (psepr x)) r tπh → hole_agree (GPField L u lb K la) x r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite H1. split_and!; [|intros o fb Hb; by rewrite H2|done].
    have -> : phd (psepr x) -:: ptl (psepr x) = psepr x by destruct (psepr x). apply psep_app.
  Qed.

  Lemma hole_agree_concat_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r0 px xs r tπh :
    hole_agree K (take (px_len px (length xs)) xs) r tπh → hole_agree (PConcatL K r0 px) xs r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite H1 take_drop.
    split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_concat_r {𝔅 𝔄} l0 (K: pctx 𝔅 (sliceₛ 𝔄)) px xs r tπh :
    hole_agree K (drop (px_len px (length xs)) xs) r tπh → hole_agree (PConcatR l0 K px) xs r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite H1 take_drop.
    split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_sliceat {𝔅 𝔄} lt0 px w (K: pctx 𝔅 𝔄) xs r tπh :
    px_len px 0 < length xs →
    hole_agree K (nth (px_len px 0) xs w) r tπh → hole_agree (PSliceAt lt0 px w K) xs r tπh.
  Proof.
    intros Hk [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget] in *. rewrite H1 list_insert_nth_id //. split_and!; [done| |done].
    intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_elem {𝔅 𝔄} w (K: pctx 𝔅 𝔄) xs r tπh :
    hole_agree K (hd w xs) r tπh → hole_agree (PElem w K) xs r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree. destruct xs as [|x xs]; [done|].
    cbn [pctx_bset pctx_bget hd] in *. rewrite H1. split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_asslice {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) xs r tπh :
    hole_agree K (array_to_list xs) r tπh → hole_agree (PAsSlice n ty K) xs r tπh.
  Proof.
    intros [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite H1 parray_set_to_list.
    split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_asarray {𝔅 𝔄} k `{!ArrayLen k} ty w (K: pctx 𝔅 (arrayₛ k 𝔄)) xs r tπh :
    length xs = k → hole_agree K (parray_set k w xs) r tπh → hole_agree (PAsArray k ty w K) xs r tπh.
  Proof.
    intros Hl [H Hbr]. split; last first.
    { intros n0 fb0 π0 Hl0 Hg0. cbn [pctx_bget pctx_bmk] in Hg0 |- *. by apply (Hbr n0 fb0 π0). }
    intros Hm B HB. destruct (H Hm B HB) as (H1 & H2 & H3). rewrite /pctx_bagree.
    cbn [pctx_bset pctx_bget]. rewrite decide_True // H1 array_to_list_parray parray_to_list_set //.
    split_and!; [done| |done]. intros o fb Hb. by rewrite H2.
  Qed.

  Lemma hole_agree_opened {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) x r tπh :
    hole_agree K x r tπh → hole_agree (POpened ty κo κl K) x r tπh.
  Proof. done. Qed.

  Lemma pctx_obgown_hole_agree {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    pctx_in_region K → prfn_pmeta r = pm → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜hole_agree K x r tπh⌝.
  Proof.
    iIntros (Hreg Hpm Hpx) "Fr".
    iAssert ⌜hole_bagree K x r tπh⌝%I with "[Fr]" as %Hb.
    { rewrite /hole_bagree /pctx_bagree. iIntros (Hnm B HB). by iApply (pctx_obgown_agree with "Fr"). }
    iPureIntro. split; [done|]. intros n0 fb0 π0 _. by rewrite pctx_bget_reg.
  Qed.

  (** The root box of a region, at the pins of its pointee tree [tπ']. *)
  Lemma hole_agree_own_reg {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') l' bs (y: ~~𝔄') ζm q r tπh tπ' :
    (∀ π, bt_bytes (tπ' π) = prfn_breg (pctx_rfn K y ζm q r) bs π) →
    (∀ π, bmark_ok (bt_marks (tπ' π)) bs) →
    pctx_mplug K y ζm q r (prfn_pmeta r) (length bs) tπh →
    (pctx_in_region K → ∀ π, pctx_hole_offset K y + length (bt_bytes (tπh π)) ≤ length (bt_bytes (tπ' π)) ∧
      list_inserts (pctx_hole_offset K y) (bt_bytes (tπh π)) (bt_bytes (tπ' π)) = bt_bytes (tπ' π)) →
    (pctx_in_region K → ∀ π,
      list_inserts (pctx_hole_offset K y) (pctx_rmk K (bt_marks (tπh π))) (bt_marks (tπ' π)) = bt_marks (tπ' π)) →
    hole_agree K y r tπh → hole_agree (GPOwn bo n K) ((l', bs), y) r tπh.
  Proof.
    intros Hpin Hmk Hmp Hself Hmself [Hag Hbr]. split; last first.
    { intros n0 fb π Hl Hg. cbn [pctx_bget pctx_bmk fst snd] in Hg |- *.
      destruct (pctx_in_region K) eqn:Hreg; [|by apply (Hbr n0 fb π)].
      injection Hg as <-. subst n0.
      have Hr : pctx_in_region K by rewrite Hreg.
      destruct (Hself I π) as [Hs1 Hs2].
      have HlT : length (bt_bytes (tπ' π)) = length bs by rewrite Hpin prfn_breg_length.
      have HH := list_slice_inserts_self _ _ _ Hs1 Hs2.
      set M := prfn_bmask (pctx_rfn K y ζm q r) (length bs) π.
      have HM : list_slice (pctx_hole_offset K y) (length (bt_bytes (tπh π))) M =
          prfn_bmask r (length (bt_bytes (tπh π))) π.
      { rewrite -{1}(length_prfn_bmask r (length (bt_bytes (tπh π))) π).
        apply list_slice_inserts_self; [rewrite /M !length_prfn_bmask; lia|].
        rewrite /M -(Hmp Hr π r) //. }
      have Hls : length (list_slice (pctx_hole_offset K y) (length (bt_bytes (tπh π))) bs) =
          length (bt_bytes (tπh π)).
      { rewrite /list_slice length_take length_drop. lia. }
      split.
      - rewrite -{1}HH Hpin /prfn_breg Hls -HM list_slice_bover. done.
      - have HlM : length (pctx_rmk K (bt_marks (tπh π))) = length (bt_bytes (tπh π)).
        { by rewrite length_pctx_rmk length_bt_marks. }
        have HMk : list_slice (pctx_hole_offset K y) (length (bt_bytes (tπh π))) (bt_marks (tπ' π)) =
            pctx_rmk K (bt_marks (tπh π)).
        { rewrite -{1}HlM. apply list_slice_inserts_self; [rewrite length_bt_marks; lia|exact (Hmself I π)]. }
        rewrite /bmark_ok -HMk -list_slice_bover. f_equal. apply (Hmk π). }
    intros Hnm B HB. destruct (Hag Hnm B HB) as (Hag1 & Hins & Hget).
    have Hbs : pctx_in_region K → list_inserts (pctx_hole_offset K y) B bs = bs.
    { intros Hreg. set π := @inhabitant _ proph_asn_inhabited.
      destruct (Hself Hreg π) as [Hs1 Hs2]. rewrite HB in Hs1 Hs2.
      set M := prfn_bmask (pctx_rfn K y ζm q r) (length bs) π.
      have HM : list_inserts (pctx_hole_offset K y) (replicate (length B) None) M = M.
      { rewrite /M -(HB π) -(Hnm _ π) -(Hmp Hreg π r) //. }
      apply (bagree _ M bs B (bt_bytes (tπ' π))); [by rewrite length_prfn_bmask|by rewrite Hpin|done|done|].
      intros j Hj. have HlM : length M = length bs by rewrite length_prfn_bmask.
      have Hlt : length (bt_bytes (tπ' π)) = length bs by rewrite Hpin prfn_breg_length.
      rewrite -HM lookup_inserts_gen decide_True; [|by rewrite length_replicate].
      rewrite decide_True; [|lia]. apply lookup_replicate. split; [done|lia]. }
    rewrite /pctx_bagree. cbn [pctx_bset pctx_bget fst snd]. split_and!.
    - rewrite Hag1. destruct (pctx_in_region K) eqn:Hreg; [|done]. rewrite Nat.add_0_r Hbs //.
    - intros o fb Hb. rewrite Hins //. destruct (pctx_in_region K) eqn:Hreg; [|done].
      rewrite Nat.add_0_r list_inserts_nest // Hbs //.
    - intros fb''. destruct (pctx_in_region K) eqn:Hreg; [|apply Hget].
      intros [= <-]. apply list_slice_inserts_self; [|by apply Hbs].
      set π := @inhabitant _ proph_asn_inhabited. destruct (Hself I π) as [Hs1 _].
      rewrite HB Hpin prfn_breg_length in Hs1. done.
  Qed.

  (** At the whole referent of a unique borrow at [κ] ([pctx_uend]), the inclusion of [κ] in
      the lifetime of the folded type of the hole, which the node of the borrow holds: the
      access results export it, so that [pctx_lft K] gives the lifetimes of a conversion
      ([pctx_ulft K lt], [pctx_ulft_uincl]). *)
  Definition pctx_uincl {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) : iProp Σ :=
    match pctx_uend K with Some κ => κ ⊑ ty_lft (lty_fold lt) | None => True end.

  Global Instance pctx_uincl_persistent {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : Persistent (pctx_uincl K lt).
  Proof. rewrite /pctx_uincl. case_match; apply _. Qed.

  Lemma pctx_uincl_none {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : pctx_uend K = None → ⊢ pctx_uincl K lt.
  Proof. intros Hu. by rewrite /pctx_uincl Hu. Qed.

  Lemma pctx_ulft_uincl {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt : pctx_uincl K lt -∗ pctx_lft K ⊑ pctx_ulft K lt.
  Proof.
    rewrite /pctx_uincl /pctx_ulft. destruct (pctx_uend K) as [κ|] eqn:Hu; iIntros "#I";
      (iApply llftl_incl_glb; [iApply guards_refl|]).
    - iApply llftl_incl_trans; [by iApply pctx_lft_uend|done].
    - iApply lft_incl_static.
  Qed.

  Lemma pctx_ulft_uincl_l {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt κx :
    pctx_uincl K lt -∗ pctx_lft K ⊓ κx ⊑ pctx_ulft K lt ⊓ κx.
  Proof.
    iIntros "#I". iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
    iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply pctx_ulft_uincl.
  Qed.

  Lemma pctx_uincl_uniq {𝔅 𝔄} κ (K: pctx 𝔅 𝔄) lt :
    pctx_nonempty K → pctx_uincl (PUniq κ K) lt ⊣⊢ pctx_uincl K lt.
  Proof. intros HK. by destruct K. Qed.

  Lemma pctx_lft_uincl_fold {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ lt :
    pctx_uend K = Some κ → pctx_uincl K lt -∗ pctx_lft K ⊑ ty_lft (lty_fold lt).
  Proof.
    iIntros (Hu) "#I". iApply llftl_incl_trans; [by iApply pctx_ulft_uincl|]. by iApply pctx_ulft_uend_fold.
  Qed.

  (** A guard of [pctx_lft K] (and [κx]) is one of [pctx_ulft K lt] given [pctx_uincl K lt]. *)
  Lemma guards_ulft_uincl {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt κx (G: iProp Σ) :
    pctx_uincl K lt -∗ (G &&{↑NllftG}&&> @[pctx_lft K ⊓ κx]) -∗ G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx].
  Proof. iIntros "#I #G". iApply (guards_transitive with "G"). by iApply pctx_ulft_uincl_l. Qed.

  (** The closer of an access to the hole of [K] (see the head of the file), whose root is at
      the flag [o] of the interpretation ([ltype_own_ogcp]: inside the body of a unique borrow
      or not) and at the flag [v] of a fat position, at the byte tree [tπ]: the hole is at the
      flag [o], at the flag [pctx_hfat K v] of a fat position (the root's along tail steps; a fat
      position in the body of a unique borrow) and at its tree [tπh] ([hole_bown]). The new
      hole satisfies [hole_ok] with the old one, and the root closes at the value
      [pctx_xset K x ob] (the bytes [fb] of [ob = Some fb] written into the records above the
      hole). The new hole is at the backend [bkh] of the old one, and satisfies [hole_xcond] in
      the mode [xb] of the access. The pointer cells come back at their bytes [bss]. The new
      pattern [p'] of the hole
      has blocked lifetimes and lifetimes kept alive by opened nodes ([pat_okeys]) among those
      of the old pattern [p], or as in [pat_mix]: the enclosing unique borrow nodes keep the
      inclusions of the latter ([oincl]). *)
  Definition pctx_gcloser (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (bk: bkend) (o v iv: bool) (lt: lty 𝔅) (m: nat)
      (p: lpat) (r: prfn 𝔅) (x: ~~𝔄) (ζm: blk_map) (q: lpath) (tπh: proph btree) (bkh: bkend)
      (tπ: proph btree) (bss: list (bkend * list abyte)) (d g: nat) (tid: thread_id) (l: thin_ptr) (E: coPset) (G G': iProp Σ) : iProp Σ :=
    ∀ (lt': lty 𝔅) p' r' dh' gh' dn gn ζl' (qq: Qp) (R: iProp Σ) ob tπh',
      ⌜lty_hok K lt'⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗ ⌜lty_size lt' = lty_size lt⌝ -∗
      ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' (ζl ++ ζl')⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜lty_rok lt' p' r'⌝ -∗
      ⌜prfn_lshape lt' r'⌝ -∗ ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
      ⌜hole_ok K (pctx_kind K (Owned m) x) ob r r' tπh tπh'⌝ -∗ ⌜hole_xcond xb K lt r lt' r' p'⌝ -∗
      ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
      (⌜pat_blk_lfts p' ⊆ pat_blk_lfts p ∧ pat_okeys p' ⊆ pat_okeys p⌝ ∨ pat_mix (pctx_ulfts K) p p') -∗
      ⧖(S dn `max` gn) -∗ G' -∗ pctx_bptrs K (lty_size lt) x l bss -∗ qq:+[ζl'] -∗
      (qq:+[ζl'] ={E}=∗ hole_bown bkh o (pctx_hfat K v) (pctx_hinv K iv) lt' (pctx_kind K (Owned m) x) p' r' tπh'
          dh' gh' tid (pctx_thin_ptr K (lty_size lt) x l) ∗ R) ={E}=∗
      ∃ tπ', ⌜pctx_rbytes K x tπh' tπ tπ'⌝ ∗
        ltype_obownb bk o false v iv (pctx_plug K lt') m (pctx_pat K p') (pctx_rfn K (pctx_xset K x ob) ζm q r')
          tπ' dn gn tid l ∗ G ∗ R.

  (** The result of an access of mode [xb]: the hole at a backend [bkh] ([hole_bk]). *)
  Definition pctx_gacc_res (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (bk: bkend) (o v iv: bool) (lt: lty 𝔅) (m: nat) (p: lpat)
      (r: prfn 𝔅) (x: ~~𝔄) (ζm: blk_map) (q: lpath) (tπ: proph btree) (d g: nat) (tid: thread_id)
      (l: thin_ptr) (E: coPset) (G: iProp Σ) : iProp Σ :=
    ∃ (G': iProp Σ) dh gh tπh bkh bss, ⌜Timeless G'⌝ ∗ G' ∗ (G' &&{↑NllftG}&&> G) ∗
      ⌜dh + pctx_dlev K ≤ d ∧ gh ≤ g ∧ pctx_in K x⌝ ∗ ⌜hole_agree K x r tπh⌝ ∗ hole_bk xb (pctx_hfat K v) bkh ∗
      hole_bown bkh o (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_kind K (Owned m) x) p r tπh dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l) ∗
      pctx_bptrs K (lty_size lt) x l bss ∗ pctx_uincl K lt ∗
      pctx_gcloser xb K bk o v iv lt m p r x ζm q tπh bkh tπ bss d g tid l E G G'.

  (** The access of mode [xb] ([hole_xpre]), with a guard of the lifetime [pctx_olft K o], from
      the root at its tree at the backend [bk] (at a valid range if the hole is in its region,
      and then in memory: the root of a region below an unfolded union is the field, whose
      access is through the union's frame). *)
  Definition pctx_gacc_stmt (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (o v: bool) (lt: lty 𝔅) : Prop :=
    ∀ bk iv m p r x ζm q tπ d g tid l E G, (pctx_in_region K → bk = []) → lazyE ⊆ E → Timeless G →
    prfn_pmeta r = syn_pmeta (pctx_get K x) →
    (pctx_in_region K → ptr_valid_range l (syn_vbsize x)) → prfn_lshape lt r → hole_xpre xb K lt p →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ (G &&{↑NllftG}&&> @[pctx_olft K o]) -∗ G -∗
      £(pctx_acc_cred K m d) -∗
      ltype_obownb bk o false v iv (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ d g tid l ={E}=∗
      pctx_gacc_res xb K bk o v iv lt m p r x ζm q tπ d g tid l E G.

  (** A step whose node does not depend on the flag ([lty_fatb]) and below which the flag is
      that of a position that is not fat: the access at any flag is the one at [false]. *)
  Lemma pctx_gacc_nonfat (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) o v :
    (∀ lt', lty_fatb (pctx_plug K lt') = false) → pctx_hfat K v = pctx_hfat K false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb K o v lt.
  Proof.
    destruct v; [|done].
    iIntros (Hf Hh IH bk iv m p r x ζm q tπ d g tid l E G ???????) "LFT PROPH UNIQ Wbk Gk G £ Own".
    rewrite (ltype_bown_nonleaf (o:=o) false (pctx_plug K lt) (Hf lt)).
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & GG & % & % & #Wf & H & P & #UI & Cl)";
      [done..|].
    iModIntro. rewrite /pctx_gacc_res /pctx_gcloser Hh. iExists G', dh, gh, tπh, bkh, bss.
    iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitL "GG"; [done|]. iSplitR; [done|].
    iSplitR; [done|]. iSplitR; [iExact "Wf"|]. iSplitL "H"; [done|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' ??????????) "#Hsm Oks ⧖ G' P toks VS".
    rewrite (ltype_bown_nonleaf (o:=o) false (pctx_plug K lt') (Hf lt')).
    iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] [//] [//] [//] Hsm Oks ⧖ G' P toks VS").
  Qed.

  (** ** Accesses in a region, through the frame at byte trees ([pctx_tree.v]) *)

  (** Closing through the frame of a context below no reference, at the exclusive bytes [Xh]:
      those of the new hole if the frame sees them. *)
  Lemma pctx_gclose_frame {iv: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoRef K} `{!PctxSwf K} bk o v (lt lt': lty 𝔅) m p'
      (r r': prfn 𝔅) x ζm q tπh tπh' Xh bkh tπ d g dh' gh' dn gn tid l ob :
    prfn_lshape lt' r' → prfn_pmeta r' = prfn_pmeta r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    lty_size lt' = lty_size lt →
    hole_cond ob r r' tπh tπh' → hole_ucond K ob r r' tπh tπh' →
    (pctx_xseen K → slty_vexcl (pctx_hlen K) lt' r' = Xh (pctx_hlen K)) →
    d ≤ dn → g ≤ gn → dh' ≤ pctx_depth K dn → gh' ≤ gn →
    pctx_obgownb bk o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt' (pctx_mode K m) p' r' tπh' dh' gh' tid
      (pctx_thin_ptr K (lty_size lt) x l) -∗
    ∃ tπ', ⌜pctx_rbytes K x tπh' tπ tπ'⌝ ∗
      ltype_obownb bk o false v iv (pctx_plug K lt') m (pctx_pat K p') (pctx_rfn K (pctx_xset K x ob) ζm q r')
        tπ' dn gn tid l.
  Proof.
    iIntros (Hlsh Hpm Hpx Hsz Hc Hu Hx ????) "Fr H".
    iDestruct (pctx_obgown_change with "Fr") as (tπ') "(Fr & %Hb & %Hbm)"; [done|done|exact Hpx|exact Hc|exact Hu|].
    iDestruct (pctx_obgown_depth_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dn gn with "Fr") as "Fr"; [done|done|].
    iDestruct (ltype_bown_owned_depth_mono _ _ _ _ _ _ _ _ _ (pctx_depth K dn) gn with "H") as "H";
      [done|done|].
    iExists tπ'. iSplit; [iPureIntro; by split|]. iApply ltype_obown_gplug_close; [done| |].
    { rewrite Hpm Hpx. destruct ob; [by rewrite /pctx_xset pctx_get_bset|done]. }
    rewrite pctx_thin_ptr_xset Hsz Hpm. iFrame "H".
    iApply (pctx_obgownb_xh_hlen with "Fr"). intros Hs. rewrite /lty_vxexcl. by apply Hx.
  Qed.

  (** The exchange of the hole of an access of mode [xb] in a region whose root is at [[]]
      ([hole_xhook_shared]; [typing/pctx_xacc.v] for [xb = true]): the frame at the exclusive bytes
      of the hole and the hole at the backend [bkh] of the frame give the frame at exclusive
      bytes [Xh] and the hole at a backend [bkh'] ([[]] in an exclusive access); back, the frame
      and a new hole that satisfies [hole_xcond] give the frame at exclusive bytes [Xh'] (those
      of the new hole if the frame sees them) and the new hole at [bkh]. *)
  Definition hole_xhook (xb: bool) : Prop :=
    ∀ (iv o v: bool) 𝔅 𝔄 (K: pctx 𝔅 𝔄) E (lt: lty 𝔅) m p r x ζm q tπh bkh tπ d g dh gh tid l,
      lazyE ⊆ E → pctx_in_region K → PctxSwf K → hole_xpre xb K lt p →
      (∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)) →
      prfn_pmeta r = syn_pmeta (pctx_get K x) →
      pctx_obgown o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh (lty_vxexcl lt r) bkh tπ d g tid l -∗
      ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_mode K m) p r tπh dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l) ={E}=∗
      ∃ Xh bkh', ⌜(xb → bkh' = []) ∧ (bkh' = [] ∨ bkh' = bkh)⌝ ∗
        pctx_obgown o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh Xh bkh tπ d g tid l ∗
        ltype_obownb bkh' o false (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_mode K m) p r tπh dh gh tid
          (pctx_thin_ptr K (lty_size lt) x l) ∗
        ∀ (lt': lty 𝔅) p' r' tπh' dh' gh',
          ⌜hole_xcond xb K lt r lt' r' p'⌝ -∗ ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
          pctx_obgown o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh Xh bkh tπ d g tid l -∗
          ltype_obownb bkh' o false (pctx_hfat K v) (pctx_hinv K iv) lt' (pctx_mode K m) p' r' tπh' dh' gh'
            tid (pctx_thin_ptr K (lty_size lt) x l) ={E}=∗
          ∃ Xh', ⌜pctx_xseen K → slty_vexcl (pctx_hlen K) lt' r' = Xh' (pctx_hlen K)⌝ ∗
            pctx_obgown o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh Xh' bkh tπ d g tid l ∗
            ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt' (pctx_mode K m) p' r' tπh' dh' gh'
              tid (pctx_thin_ptr K (lty_size lt) x l).

  (** In a shared access, nothing is exchanged. *)
  Lemma hole_xhook_shared : hole_xhook false.
  Proof.
    iIntros (iv o v 𝔅 𝔄 K E lt m p r x ζm q tπh bkh tπ d g dh gh tid l _ _ _ _ _ _) "Fr H".
    iModIntro. iExists (lty_vxexcl lt r), bkh. iSplit; [iPureIntro; split; [done|by right]|]. iFrame.
    iIntros (lt' p' r' tπh' dh' gh' Hx _ _) "Fr H !>". iExists (lty_vxexcl lt' r'). iFrame "H".
    iSplit; [done|]. rewrite -(pctx_obgownb_xok K _ _ _ _ _ _ _ _ _ lt lt' _ _ _ _ _ _ _ _ Hx). iExact "Fr".
  Qed.

  (** A context in a region: through its frame. *)
  Lemma pctx_gacc_reg (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxSwf K} (lt: lty 𝔅) o v :
    hole_xhook xb → pctx_in_region K → pctx_gacc_stmt xb K o v lt.
  Proof.
    iIntros (Hk Hreg bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm Hv Hlsh Hxp) "_ _ _ _ _ G _ Own".
    have -> : bk = [] by apply Hbk.
    have ? : PctxNoRef K by apply pctx_in_region_noref.
    iDestruct (ltype_obown_gplug_open with "Own") as (tπh bkh) "(H & Fr & %Hlh)"; [done|done|by apply Hv|].
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iDestruct (pctx_obgown_bptrs _ _ _ (lty_size lt) with "Fr") as %Hptrs.
    iDestruct (pctx_obgown_hole_agree with "Fr") as %Hag; [done|done|done|].
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#Wf".
    iDestruct (pctx_obgownb_hfat with "Fr") as %Hfk.
    iEval (rewrite pctx_in_region_depth //) in "H".
    iMod (Hk with "Fr H") as (Xh bkh' [Hxb Hbk']) "(Fr & H & Xcl)"; [done..|].
    iModIntro. iExists G, d, g, tπh, bkh', []. iSplitR; [done|]. iFrame "G". iSplitR; [iApply guards_refl|].
    rewrite /pctx_gcloser pctx_in_region_dlev // pctx_in_region_kind // /hole_bown /hole_ok.
    iSplitR; [iPureIntro; split_and!; [lia|lia|done]|]. iSplitR; [done|].
    iSplitR.
    { iSplit; [iPureIntro; intros Hf; destruct Hbk' as [->| ->]; [done|by destruct (Hfk Hf) as [?|[? _]]]|].
      iSplit; [iPureIntro; exact Hxb|]. destruct Hbk' as [->| ->]; [done|by iApply "Wf"]. }
    iFrame "H". iSplitR; [by iApply (Hptrs Hreg)|].
    iSplitR; [iApply pctx_uincl_none; by apply pctx_in_region_uend|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) [Hc Hu] Hx)
      "_ _ _ G _ toks VS".
    iMod ("VS" with "toks") as "[H $]". iFrame "G".
    iMod ("Xcl" with "[//] [//] [//] Fr H") as (Xh') "(%HX & Fr & H)". iModIntro.
    iApply (pctx_gclose_frame with "Fr H"); try done. rewrite pctx_in_region_depth //. lia.
  Qed.

  (** The pointee of an owned pointer, in its region: as [ltype_obown_gplug_open] for the
      pointer, without a range for the pointer itself. *)
  Lemma pctx_gacc_own_reg (xb: bool) {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') `{!PctxSwf K} (lt: lty 𝔅) o :
    hole_xhook xb → pctx_in_region K → pctx_gacc_stmt xb (GPOwn bo n K) o false lt.
  Proof.
    iIntros (Hk Hreg bk iv m p r x ζm q tπ d g tid l E G _ ?? Hpm _ Hlsh Hxp) "_ _ _ #Wbk _ G _ Own".
    have HKn : PctxNoRef K by apply pctx_in_region_noref.
    have HKn' : PctxNoRef (GPOwn bo n K) by done.
    have Hsw : pctx_swf K by apply pctx_swf_c.
    have Htm : pctx_tpmok K by apply pctx_tpmok_c.
    have HW : PctxSwf (GPOwn bo n K) by split.
    destruct x as [[l' bs] y]. cbn [pctx_get] in Hpm.
    have Hpmr : prfn_pmeta (pctx_rfn K y ζm (false :: q) r) = pctx_rpmeta K y (prfn_pmeta r)
      by apply pctx_rfn_rpmeta.
    have Hpmy : prfn_pmeta (pctx_rfn K y ζm (false :: q) r) = syn_pmeta y
      by apply pctx_rfn_pmeta_get.
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
    iDestruct "Own" as "(%tπ' & Pt & %Hok & #Vp & %Hd & Fr0 & %Hpin & %Hpin2 & Kid)".
    have Hly : ptr_valid_range l' (syn_vbsize y).
    { destruct Hok as [Hv _]. by rewrite pctx_rfn_vbsize in Hv. }
    iDestruct (ltype_bown_len with "Kid") as %Hlk; [by rewrite pctx_rfn_vbsize|].
    rewrite pctx_rfn_vbsize // in Hlk.
    have Hbs : length bs = syn_vbsize y.
    { by rewrite -(Hlk inhabitant) Hpin prfn_breg_length. }
    iDestruct (ltype_obown_gplug_open with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done|done|done|].
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iDestruct (pctx_obgown_bptrs _ _ _ (lty_size lt) with "Fr") as %Hptrs.
    iDestruct (pctx_obgownb_umsep with "Fr") as %Hums.
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#Wf".
    iDestruct (pctx_obgownb_hfat with "Fr") as %Hfk.
    have Hmp : pctx_mplug K y ζm (false :: q) r (prfn_pmeta r) (length bs) tπh.
    { intros Hreg' π r'' Hr''. destruct (pctx_hfits_valid K y ζm (false :: q) l' Hreg' Hin Hsw Htm Hly)
        as (Hf & Hb & Hs).
      rewrite -Hpm in Hf Hs. rewrite (prfn_bmask_plug K y ζm (false :: q) r r'') //.
      by rewrite Hlh Hbs Hs. }
    iDestruct "Pt" as (bs0) "[%Htπ Cell]". iEval (rewrite Hpmy) in "Cell".
    have Hokm := proj1 (oroot_ok_m _ _) Hok.
    change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r) in Hokm. rewrite Hpmr in Hokm.
    iEval (rewrite oroot_fr_m; change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r); rewrite Hpmr) in "Fr0".
    iEval (rewrite pctx_in_region_depth //) in "H".
    iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
    iDestruct (pctx_obgown_mself with "[//] Fr") as %Hmself.
    iDestruct (pctx_obgown_hole_agree with "Fr") as %Hag; [done|done|done|].
    have Hag' : hole_agree (GPOwn bo n K) (l', bs, y) r tπh.
    { by apply (hole_agree_own_reg bo n K l' bs y ζm (false :: q) r tπh tπ'). }
    iMod (Hk with "Fr H") as (Xh bkh' [Hxb Hbk']) "(Fr & H & Xcl)"; [done..|].
    iModIntro. iExists G, (pred d), g, tπh, bkh', [(bk, bs0)]. iSplitR; [done|]. iFrame "G".
    iSplitR; [iApply guards_refl|].
    rewrite /pctx_gcloser. cbn [pctx_dlev pctx_kind pctx_hfat pctx_thin_ptr pctx_bptrs kind_laters fst snd].
    rewrite pctx_in_region_dlev // pctx_in_region_kind // /hole_bown /hole_ok.
    iSplitR; [iPureIntro; split_and!; [lia|lia|done]|]. iSplitR; [done|].
    iSplitR.
    { iSplit; [iPureIntro; intros Hf; destruct Hbk' as [->| ->]; [done|by destruct (Hfk Hf) as [?|[? _]]]|].
      iSplit; [iPureIntro; exact Hxb|]. destruct Hbk' as [->| ->]; [done|by iApply "Wf"]. }
    iFrame "H".
    iSplitL "Cell".
    { iFrame "Wbk Cell". iSplit; [|iSplit; [|by iApply (Hptrs Hreg)]].
      - iPureIntro. destruct Hok as [Hv _].
        by rewrite -(syn_vbsize_pmeta (prfn_wit (pctx_rfn K y ζm (false :: q) r))).
      - by iApply (vptr_ok_pmeta_wand _ _ _ Hpmy with "Vp"). }
    iSplitR; [iApply pctx_uincl_none; cbn [pctx_uend]; by apply pctx_in_region_uend|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) [Hc Hu] Hx)
      "_ _ _ G (_ & Cell & _) toks VS".
    iMod ("VS" with "toks") as "[H $]". iFrame "G".
    iMod ("Xcl" with "[//] [//] [//] Fr H") as (Xh') "(%HX & Fr & H)". iModIntro.
    iAssert (pctx_obgownb bk o false false (GPOwn bo n K) (lty_size lt) (prfn_pmeta r) m (l', bs, y) ζm q r tπh
      Xh' bkh tπ d g tid l) with "[Cell Fr0 Fr]" as "Fr".
    { cbn [pctx_obgownb fst snd]. iExists tπ'. rewrite -Hpmr Hpmy.
      iSplitL "Cell"; [iExists bs0; by iFrame|]. rewrite -Hpmy Hpmr.
      iAssert (vptr_okm 𝔄' l' (pctx_rpmeta K y (prfn_pmeta r))) as "#Vpm"; [rewrite -Hpmr; iExact "Vp"|].
      iFrame "Fr0 Fr Vpm". iPureIntro. split_and!; done. }
    iApply (pctx_gclose_frame (GPOwn bo n K) with "Fr H"); try done.
    cbn [pctx_depth]. rewrite pctx_in_region_depth //. simpl in *. lia.
  Qed.

  (** ** Steps outside a region (the hole is below a pointer): the bytes of the root are kept *)

  (** The pointee of an owned pointer is at a fat position ([own_bnode]); its bytes are kept,
      so is the pin. *)
  Lemma pctx_acc_own (xb: bool) {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') (lt: lty 𝔅) o :
    pctx_swf K → pctx_tpmok K → pctx_in_region K = false →
    pctx_gacc_stmt xb K o true lt → pctx_gacc_stmt xb (GPOwn bo n K) o false lt.
  Proof.
    iIntros (Hw Ht Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm0 _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £".
    destruct x as [[l' bs] y]. cbn [pctx_get fst snd] in Hpm0.
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
    iIntros "(%tπ' & Pt & %Hok & #Vp & %Hd & Fr & %Hpin & %Hpin2 & Own)".
    have Hpm2 : ∀ ob r1, prfn_pmeta r1 = prfn_pmeta r →
        prfn_pmeta (pctx_rfn K (pctx_xset K y ob) ζm (false :: q) r1) = syn_pmeta y.
    { intros ob r1 Hr1. rewrite pctx_rfn_rpmeta // xset_rpmeta Hr1 -(pctx_rfn_rpmeta K y ζm (false :: q) r) //.
      by apply pctx_rfn_pmeta_get. }
    have Hpm1 := Hpm2 None r eq_refl. cbn [pctx_xset] in Hpm1.
    iDestruct (lc_weaken (pctx_acc_cred K (m + 1) (pred d)) with "£") as "£";
      [rewrite /pctx_acc_cred /=; destruct (pctx_ulfts K); nia|].
    iPoseProof bk_wf_nil as "W0".
    iMod (IH [] with "LFT PROPH UNIQ W0 Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [by intros|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iDestruct "Pt" as (bs0) "[%Htπ Cell]".
    iModIntro. iExists G', dh, gh, tπh, bkh, ((bk, bs0) :: bss). iSplitR; [done|]. iSplitL "G'"; [done|].
    iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_own_noreg|]. iSplitR; [iExact "Wf"|].
    cbn [pctx_kind pctx_hfat pctx_thin_ptr pctx_bptrs kind_laters fst snd]. iSplitL "H"; [done|].
    iSplitL "Cell P".
    { rewrite Hpm1. iFrame "Wbk Cell P". iSplit.
      - iPureIntro. destruct Hok as [Hv _].
        by rewrite -(syn_vbsize_pmeta (prfn_wit (pctx_rfn K y ζm (false :: q) r))).
      - by iApply (vptr_ok_pmeta_wand _ _ _ Hpm1 with "Vp"). }
    iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks #⧖ G' (_ & Cell & _ & _ & P) toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' (pred dn) gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks [] G' P toks VS")
      as (tπ'') "(%Hb & Own & $ & $)"; [simpl in *; lia|..].
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    iModIntro. rewrite xset_own_noreg //. cbn [fst snd].
    iExists tπ. iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /=. by split. }
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb. iExists tπ''.
    have Hpm3 : syn_pmeta (prfn_wit (pctx_rfn K (pctx_xset K y ob) ζm (false :: q) r')) =
        syn_pmeta (prfn_wit (pctx_rfn K y ζm (false :: q) r)).
    { change (prfn_pmeta (pctx_rfn K (pctx_xset K y ob) ζm (false :: q) r') =
        prfn_pmeta (pctx_rfn K y ζm (false :: q) r)). by rewrite Hpm2 // Hpm1. }
    rewrite (oroot_fr_pmeta n (prfn_wit (pctx_rfn K y ζm (false :: q) r))) //.
    rewrite (oroot_ok_pmeta l' (prfn_wit (pctx_rfn K y ζm (false :: q) r))) //.
    rewrite (vptr_ok_pmeta l' _ (prfn_wit (pctx_rfn K y ζm (false :: q) r))) //.
    rewrite Hpm2 //. iFrame "Fr Own Vp". iSplitL "Cell"; [iExists bs0; by iFrame|].
    iPureIntro. split_and!; [done|simpl in *; lia| |intros π; rewrite Hbm; apply Hpin2]. intros π.
    rewrite Hb Hpin /prfn_breg xset_masks // (prfn_bmask_noreg K y ζm (false :: q) r r') //.
  Qed.

  Lemma pctx_acc_sum (xb: bool) {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) (lt: lty 𝔅) o :
    pctx_in_region K = false → pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PSum EL tyl i w K) o false lt.
  Proof.
    iIntros (Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_plug pctx_pat pctx_rfn pctx_get] in Hpm |- *.
    rewrite /psum_proj_or in Hpm |- *. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
    { cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iDestruct "Own" as "[]". }
    cbn [ltype_obownb]. rewrite (sum_bnodeb_sum bk). iDestruct "Own" as (b1 b2 tπ') "(%Htπ & Rest & Own)".
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. rewrite /pctx_gacc_res /pctx_gcloser.
    cbn [pctx_kind pctx_hfat pctx_thin_ptr pctx_bptrs pctx_dlev pctx_in pctx_ulfts kind_laters].
    rewrite /psum_proj_or Hy. iExists G', dh, gh, tπh, bkh, bss.
    iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by eapply hole_agree_sum|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' P toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ'') "(%Hb & Own & $ & $)"; [done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    iModIntro. iExists (λ π, bt_mid (inr <$> b1) (tπ'' π) (inr <$> b2)). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π;
        [by rewrite Htπ /bt_mid /= Hb|by rewrite Htπ !bt_marks_mid Hbm]. }
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite (xset_sum (EL:=EL) tyl i w K x y ob Hy).
    cbn [ltype_obownb]. rewrite (sum_bnodeb_sum bk). iExists b1, b2, tπ''. by iFrame.
  Qed.

  (** The field of an unfolded union, with the hole below a pointer: the field is at the backend
      of the storage of the node ([ltype_obown_union_field]); its bytes, marks and masks are
      kept, so the node is rebuilt from the same storage ([union_tbuild]). *)
  Lemma pctx_acc_union (xb: bool) {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) (lt: lty 𝔅) o :
    pctx_swf K → pctx_tpmok K → pctx_in_region K = false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PUnionF UL tyl os i w K) o false lt.
  Proof.
    iIntros (Hw Ht Hreg IH bk iv m p r x ζm q tπ d g tid l E G _ ?? Hpm _ Hlsh Hxp)
      "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_get] in Hpm.
    have Hhp : pctx_hasptr K = true.
    { by rewrite -(negb_involutive (pctx_hasptr K)) -pctx_in_region_hasptr Hreg. }
    have Hux : PctxUExcl (PUnionF UL tyl os i w K) ↔ PctxUExcl K.
    { rewrite /PctxUExcl /= Hhp /=. done. }
    have HxpK : hole_xpre xb K lt p.
    { intros Hb Hs. rewrite -Hux. apply Hxp; [done|]. cbn [pctx_xseen]. by rewrite Hreg. }
    destruct (decide (upat_p x.2 = uf_pat os i)) as [Hp|Hp]; last first.
    { iRevert "Own". cbn [pctx_rfn ltype_obownb]. rewrite decide_False //.
      rewrite /union_cnode /prfn_dummy. by iIntros "[]". }
    have [y Hy] := uf_pat_lookup _ _ _ Hp.
    rewrite (union_get_Some i x y w Hy) in Hpm.
    iRevert "Own". rewrite (pctx_rfn_union tyl os i w K x y ζm q r Hp Hy). cbn [pctx_plug pctx_pat].
    iIntros "Own".
    iDestruct (ltype_obown_union_field with "Own")
      as "[%Hap (%γ & %fbs & %tπs & %Hpure & %Hγ & #Sto & Sl & Sibs & Own)]"; [done|].
    destruct Hpure as (Hlen & Hal & Htp & Hfr & [Hcp Hnm] & Htd & Hms & Hxn).
    iAssert (bk_wf (γ :: bk)) as "#Wγ"; [by iFrame "Sto Wbk"|].
    iMod (IH (γ :: bk) with "LFT PROPH UNIQ Wγ Gk G £ Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & %Hdin & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. rewrite /pctx_gacc_res /pctx_gcloser.
    cbn [pctx_kind pctx_hfat pctx_thin_ptr pctx_bptrs pctx_dlev pctx_in pctx_ulfts kind_laters].
    rewrite (union_get_Some i x y w Hy) Hy. iExists G', dh, gh, tπh, bkh, bss.
    iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|].
    iSplitR; [iPureIntro; by eapply hole_agree_union_noreg|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' P toks VS".
    apply (hole_ok_step K) in Hc; [|uexcl_step].
    have Hx' : hole_xcond xb K lt r lt' r' p'.
    { revert Hx. rewrite /hole_xcond /hole_rxok. cbn [pctx_xseen pctx_hlen pctx_shlen]. by rewrite Hreg orb_false_l. }
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [%] Hsm Oks ⧖ G' P toks VS")
      as (tπi') "(%Hb & Own & $ & $)"; [done|done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    set vm := uf_pat os i.
    have Hvi : vm !! fin_to_nat i = Some true := uf_pat_self os i.
    have Hfi := λ π, union_tpin_field _ _ _ _ _ _ π i Htp Hlen Hvi.
    have Hmi : ∀ π, prfn_bmask (pctx_rfn K (pctx_xset K y ob) ζm (fcode i ++ q) r') (syn_bsize (𝔄l !!ₗ i)) π =
        prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π.
    { intros π. by rewrite xset_masks // (prfn_bmask_noreg K y ζm (fcode i ++ q) r r'). }
    have Hex : slty_vexcl None (pctx_plug K lt') (pctx_rfn K (pctx_xset K y ob) ζm (fcode i ++ q) r') =
        slty_vexcl None (pctx_plug K lt) (pctx_rfn K y ζm (fcode i ++ q) r).
    { have HinK : pctx_in K y by destruct Hdin as (_ & _ & ?).
      have HinK' : pctx_in K (pctx_xset K y ob) by destruct ob; [apply pctx_in_bset|].
      rewrite !slty_vexcl_plug // (pctx_svexcl_noreg None K _ _ _ _ (lty_vxexcl lt r) Hreg).
      rewrite /pctx_xset. apply pctx_svexcl_xset. }
    destruct (union_tpin_tbuild UL 𝔄l fbs vm (fin_upd tπs i tπi') (λ π, bt_bytes (tπ π))) as [ET Htp'].
    { intros π. apply (proj1 (Htp π)). }
    { done. }
    { intros π j Hj. destruct (decide (j = i)) as [->|Hji].
      - rewrite fin_upd_eq (Hb π). destruct (Hfi π) as (Hli & _ & Hf'). by split.
      - rewrite fin_upd_ne //. destruct (union_tpin_field _ _ _ _ _ _ π j Htp Hlen Hj) as (Hlj & _ & Hfj).
        by split. }
    { intros π k Hf'. by apply (proj2 (proj2 (Htp π))). }
    iModIntro. iExists (λ π, bt_leaf (union_tbuild UL 𝔄l fbs vm (λ j, bt_bytes (fin_upd tπs i tπi' j π)))).
    iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π; rewrite /bt_leaf /= ?ET; [done|].
      rewrite bt_marks_BT ?length_replicate // (Hnm π). }
    rewrite (xset_union tyl os i w K x y ob Hreg Hy).
    have Hy' : (union_put i x (pctx_xset K y ob)).2 -!! i = Some (pctx_xset K y ob)
      by apply (pset_lookup (F:=λ 𝔄, option (~~𝔄))).
    have Hp' : upat_p (union_put i x (pctx_xset K y ob)).2 = uf_pat os i
      by rewrite upat_p_union_put; [done|by eexists].
    rewrite (pctx_rfn_union tyl os i w K _ (pctx_xset K y ob) ζm q r' Hp' Hy'). cbn [pctx_plug pctx_pat].
    rewrite /union_put. cbn [fst snd]. rewrite uentries_rfn_pset ltype_obown_union_field //.
    iSplit; [done|]. iExists γ, fbs, (fin_upd tπs i tπi'). rewrite Hex. iFrame "Sto Sl".
    iSplitR.
    { iPureIntro. refine (conj _ (conj _ (conj _ (conj _ (conj (conj _ _) (conj _ (conj _ _)))))));
        [done|done|done|done| | |by apply union_tbuild_tdep| |done].
      - intros π. rewrite /union_fchunks /bt_leaf /= ET -/(union_fchunks UL 𝔄l _) (Hcp π).
        by apply prfn_uchunks_ext_i.
      - intros π. rewrite /bt_leaf /= bt_marks_BT // length_replicate //.
      - by apply (union_msep_ext_i _ _ _ (pctx_rfn K y ζm (fcode i ++ q) r)). }
    iSplitR; [done|]. iSplitL "Sibs".
    { iApply (big_sepL_mono with "Sibs"). intros k j _. case_decide as Hji; [done|].
      rewrite fin_upd_ne //. apply uchild_mono; [done|]. intros c c' Hc1 Hc2. rewrite Hc1 in Hc2.
      injection Hc2 as <-. rewrite /ults_bcs hmap_hlookup in Hc1. destruct (os +!! j) as [ltj|]; [|done].
      injection Hc1 as <-. intros. apply ltype_bown_owned_depth_mono; simpl in *; lia. }
    rewrite fin_upd_eq. iFrame "Own".
  Qed.

  (** Slice places: as structs. *)
  Lemma ltype_obown_concat_l {iv: bool} {bk o 𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (r0: lty (sliceₛ 𝔄)) px lt m p r x ζm q
      tπ d g tid l :
    pctx_sstep K → pctx_swf K → lty_pshape r0 →
    ltype_obownb bk o false false iv (pctx_plug (PConcatL K r0 px) lt) m (pctx_pat (PConcatL K r0 px) p)
      (pctx_rfn (PConcatL K r0 px) x ζm q r) tπ d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length x) ≤ length x⌝ ∗ ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
    ltype_obownb bk o false false iv (pctx_plug K lt) m (pctx_pat K p)
      (pctx_rfn K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r) tπ1 d g tid l ∗
    ltype_obownb bk o false true iv r0 m (lty_pat r0) (lty_rfn r0 (drop (px_len px (length x)) x) ζm (fcode 1 ++ q))
      tπ2 d g tid (l +ₗ (px_len px (length x) * syn_bsize 𝔄)%nat).
  Proof.
    intros Hs Hw Hsh. rewrite /= /concat_bnode length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length'; [|by rewrite (length_pctx_rfn K) // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
    rewrite (ltype_bown_nonleaf false (pctx_plug K lt)) //. by apply pctx_sstep_fatb.
  Qed.

  Lemma ltype_obown_concat_r {iv: bool} {bk o 𝔅 𝔄} (l0: lty (sliceₛ 𝔄)) (K: pctx 𝔅 (sliceₛ 𝔄)) px lt m p r x ζm q
      tπ d g tid l :
    pctx_sstep K → pctx_swf K → lty_pshape l0 →
    ltype_obownb bk o false false iv (pctx_plug (PConcatR l0 K px) lt) m (pctx_pat (PConcatR l0 K px) p)
      (pctx_rfn (PConcatR l0 K px) x ζm q r) tπ d g tid l ⊣⊢
    ⌜px_ok px ∧ px_len px (length x) ≤ length x⌝ ∗ ∃ tπ1 tπ2, ⌜∀ π, tπ π = bt_app (tπ1 π) (tπ2 π)⌝ ∗
    ltype_obownb bk o false true iv l0 m (lty_pat l0) (lty_rfn l0 (take (px_len px (length x)) x) ζm (fcode 0 ++ q))
      tπ1 d g tid l ∗
    ltype_obownb bk o false false iv (pctx_plug K lt) m (pctx_pat K p)
      (pctx_rfn K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r) tπ2 d g tid
      (l +ₗ (px_len px (length x) * syn_bsize 𝔄)%nat).
  Proof.
    intros Hs Hw Hsh. rewrite /= /concat_bnode length_app (length_pctx_rfn K) //.
    rewrite length_lty_rfn_pshape // -length_app take_drop.
    destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
    { iSplit; [iIntros "[% _]"|iIntros "[% _]"]; naive_solver. }
    rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_pshape // length_take_le..].
    rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
    rewrite (ltype_bown_nonleaf false (pctx_plug K lt)) //. by apply pctx_sstep_fatb.
  Qed.

  Lemma pctx_acc_concat_l (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) r0 px (lt: lty 𝔅) o :
    pctx_sstep K → pctx_swf K → lty_pshape r0 → pctx_in_region K = false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PConcatL K r0 px) o false lt.
  Proof.
    iIntros (Hs Hw Hsh Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    rewrite ltype_obown_concat_l //. iDestruct "Own" as "(%Hp & %tπ1 & %tπ2 & %Htπ & Own & B)".
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_concat_l|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [iFrame; iPureIntro; naive_solver|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' [_ P] toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ1') "(%Hb & Own & $ & $)"; [done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    have Ex1 : take (px_len px (length x)) (pctx_xset (PConcatL K r0 px) x ob) = pctx_xset K (take (px_len px (length x)) x) ob.
    { destruct ob; [apply take_concat_bset|done]. }
    have Ex2 : drop (px_len px (length x)) (pctx_xset (PConcatL K r0 px) x ob) = drop (px_len px (length x)) x.
    { destruct ob; [apply drop_concat_bset_l|done]. }
    have Ex3 : length (pctx_xset (PConcatL K r0 px) x ob) = length x.
    { destruct ob; [|done]. simpl. by rewrite length_app pctx_bset_length -length_app take_drop. }
    iModIntro. iExists (λ π, bt_app (tπ1' π) (tπ2 π)). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π;
        [by rewrite Htπ /bt_app /= Hb|by rewrite Htπ !bt_marks_app Hbm]. }
    rewrite ltype_obown_concat_l // Ex3 Ex1 Ex2. iSplit; [done|]. iExists tπ1', tπ2.
    iSplit; [done|]. iFrame "Own".
    iApply (ltype_bown_owned_depth_mono with "B"); lia.
  Qed.

  Lemma pctx_acc_concat_r (xb: bool) {𝔅 𝔄} l0 (K: pctx 𝔅 (sliceₛ 𝔄)) px (lt: lty 𝔅) o :
    pctx_sstep K → pctx_swf K → lty_pshape l0 → pctx_in_region K = false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PConcatR l0 K px) o false lt.
  Proof.
    iIntros (Hs Hw Hsh Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    rewrite ltype_obown_concat_r //. iDestruct "Own" as "(%Hp & %tπ1 & %tπ2 & %Htπ & B & Own)".
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_concat_r|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [iFrame; iPureIntro; naive_solver|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' [_ P] toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ2') "(%Hb & Own & $ & $)"; [done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    have Ex1 : take (px_len px (length x)) (pctx_xset (PConcatR l0 K px) x ob) = take (px_len px (length x)) x.
    { destruct ob; [apply take_concat_bset_r|done]. }
    have Ex2 : drop (px_len px (length x)) (pctx_xset (PConcatR l0 K px) x ob) = pctx_xset K (drop (px_len px (length x)) x) ob.
    { destruct ob; [apply drop_concat_bset|done]. }
    have Ex3 : length (pctx_xset (PConcatR l0 K px) x ob) = length x.
    { destruct ob; [|done]. simpl. by rewrite length_app pctx_bset_length -length_app take_drop. }
    iModIntro. iExists (λ π, bt_app (tπ1 π) (tπ2' π)). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π;
        [by rewrite Htπ /bt_app /= Hb|by rewrite Htπ !bt_marks_app Hbm]. }
    rewrite ltype_obown_concat_r // Ex3 Ex1 Ex2. iSplit; [done|]. iExists tπ1, tπ2'.
    iSplit; [done|]. iFrame "Own".
    iApply (ltype_bown_owned_depth_mono with "B"); lia.
  Qed.

  (** The tree of a slice place with the tree of the element [k] replaced by one of the same
      bytes and marks. *)
  Lemma elems_tree_replace_same (tπs: list (proph btree)) k tπk tπk' π :
    tπs !! k = Some tπk →
    bt_bytes (tπk' π) = bt_bytes (tπk π) → bt_marks (tπk' π) = bt_marks (tπk π) →
    bt_bytes (elems_tree (<[k := tπk']> tπs) π) = bt_bytes (elems_tree tπs π) ∧
    bt_marks (elems_tree (<[k := tπk']> tπs) π) = bt_marks (elems_tree tπs π).
  Proof.
    intros Hk Hb Hm. have Hlt : k < length tπs by eapply lookup_lt_Some.
    have Hk' : <[k := tπk']> tπs !! k = Some tπk' by rewrite list_lookup_insert.
    rewrite (elems_tree_at _ _ _ _ Hk') (elems_tree_at _ _ _ _ Hk) take_insert // drop_insert_gt; [|lia].
    rewrite !bt_marks_app Hm. split; [|done]. rewrite /bt_app /= Hb //.
  Qed.

  Lemma pctx_acc_sliceat (xb: bool) {𝔅 𝔄} lt0 px w (K: pctx 𝔅 𝔄) (lt: lty 𝔅) o :
    pctx_in_region K = false → pctx_gacc_stmt xb K o false lt →
    pctx_gacc_stmt xb (PSliceAt lt0 px w K) o false lt.
  Proof.
    iIntros (Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_plug pctx_pat pctx_rfn pctx_get] in Hpm |- *.
    cbn [ltype_obownb]. rewrite /sliceat_bnode /pat_nth /=.
    iDestruct "Own" as "([%Hok %Hk] & %tπs & %Htπ & E)". rewrite length_imap in Hk.
    iDestruct (elems_bnode_focus (px_len px 0) _ _ _ _ x w with "E") as (tπk Htk) "[Sibs Kid]"; [done|].
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Kid") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|].
    iSplitR; [iPureIntro; by apply hole_agree_sliceat|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [iFrame; iPureIntro; by split|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (Hdn & Hgn & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' [_ P] toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ1') "(%Hb & Own & $ & $)"; [done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    have Ex : pctx_xset (PSliceAt lt0 px w K) x ob = <[px_len px 0 := pctx_xset K (nth (px_len px 0) x w) ob]> x.
    { destruct ob; [done|]. by rewrite /= list_insert_nth_id. }
    have Hlt : px_len px 0 < length tπs by eapply lookup_lt_Some.
    iModIntro. iExists (elems_tree (<[px_len px 0 := tπ1']> tπs)). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks. cbn [pctx_in_region]. rewrite Hreg.
      split; intros π; destruct (elems_tree_replace_same tπs _ tπk tπ1' π Htk (Hb π) (Hbm π)) as [E1 E2];
        by rewrite Htπ. }
    rewrite Ex. cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /sliceat_bnode /pat_nth /=.
    iSplit; [iPureIntro; rewrite length_imap length_insert; by split|].
    iExists (<[px_len px 0 := tπ1']> tπs). iSplit; [done|].
    rewrite (elems_bnode_focus (px_len px 0) _ _ _ _ _ w); [|by rewrite length_insert].
    iExists tπ1'. iSplit; [iPureIntro; by rewrite list_lookup_insert|].
    rewrite big_sepL2_insert_triv_l; [|intros; by rewrite decide_True].
    rewrite big_sepL2_insert_triv_r; [|intros; by rewrite decide_True].
    rewrite nth_list_insert //. iFrame "Own".
    iApply (big_sepL2_mono with "Sibs"). intros j ?? _ _. case_decide; [done|].
    apply ltype_bown_owned_depth_mono; lia.
  Qed.

  Lemma pctx_acc_elem (xb: bool) {𝔅 𝔄} w (K: pctx 𝔅 𝔄) (lt: lty 𝔅) o :
    pctx_in_region K = false → pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PElem w K) o false lt.
  Proof.
    iIntros (Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_plug pctx_pat pctx_rfn pctx_get] in Hpm |- *.
    destruct x as [|x0 [|x1 xs]]; cbn [ltype_obownb]; rewrite /array_bnode /=;
      [by iDestruct "Own" as "[% _]"| |by iDestruct "Own" as "[% _]"].
    iDestruct "Own" as "[_ (%tπs & %Htπ & Els)]". rewrite /elems_bnode.
    iDestruct (big_sepL2_length with "Els") as %Hn.
    destruct tπs as [|tπ1 [|]]; [done| |done].
    rewrite big_sepL2_singleton /pat_nth /= ?Nat.mul_0_l shift_thin_ptr_0_nat.
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Els") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_elem|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [by iFrame|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' [_ P] toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ1') "(%Hb & Own & $ & $)"; [done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    have Ex : pctx_xset (PElem w K) [x0] ob = [pctx_xset K x0 ob] by destruct ob.
    iModIntro. iExists (λ π, elems_tree [tπ1'] π). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π;
        [rewrite Htπ /elems_tree /=; by rewrite Hb|by rewrite Htπ /elems_tree !bt_marks_concat /= Hbm]. }
    rewrite Ex. cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /array_bnode /=.
    iSplit; [done|]. iExists [tπ1']. iSplit; [done|].
    rewrite /elems_bnode big_sepL2_singleton /pat_nth /= ?Nat.mul_0_l shift_thin_ptr_0_nat. done.
  Qed.

  Lemma pctx_acc_asslice (xb: bool) {𝔅 𝔄} n `{!ArrayLen n} ty (K: pctx 𝔅 (sliceₛ 𝔄)) (lt: lty 𝔅) o :
    pctx_sstep K → pctx_swf K → pctx_in_region K = false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PAsSlice n ty K) o false lt.
  Proof.
    iIntros (Hs Hw Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_plug pctx_pat pctx_rfn pctx_get ltype_obownb] in Hpm |- *.
    rewrite /asslice_bnode parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
    rewrite -(pctx_rfn_sstep K) //. iDestruct "Own" as "(Own & Pad)".
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_asslice|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' P toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [%] Hsm Oks ⧖ G' P toks VS")
      as (tπ') "(%Hb & Own & $ & $)"; [done|by apply (hole_xcond_step xb K (PAsSlice n ty K) _ _ _ _ _ eq_refl (ex_intro _ _ eq_refl))|].
    have Ex : array_to_list (pctx_xset (PAsSlice n ty K) x ob) = pctx_xset K (array_to_list x) ob.
    { destruct ob; [|done]. simpl.
      by rewrite array_to_list_parray parray_to_list_set ?pctx_bset_length ?length_array_to_list. }
    iModIntro. iExists tπ'. iSplit; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb].
    rewrite /asslice_bnode parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
    rewrite -(pctx_rfn_sstep K) // Ex. by iFrame.
  Qed.

  (** The array of a slice place ([AsArrayLty]): its refinement is that of the elements, from
      which the array refinement of the hole is recovered ([arr_join_split]). *)
  Lemma pctx_acc_asarray (xb: bool) {𝔅 𝔄} k `{!ArrayLen k} ty w (K: pctx 𝔅 (arrayₛ k 𝔄)) (lt: lty 𝔅) o :
    pctx_in_region K = false →
    pctx_gacc_stmt xb K o false lt → pctx_gacc_stmt xb (PAsArray k ty w K) o false lt.
  Proof.
    iIntros (Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    cbn [pctx_plug pctx_pat pctx_rfn pctx_get ltype_obownb] in Hpm |- *.
    rewrite /asarray_bnode. iDestruct "Own" as "[[%Hk0 %Hes] Own]".
    destruct (decide (length x = k)) as [Hl|Hl]; last first.
    { exfalso. apply Hl. rewrite -(length_arr_rfn k x (pctx_rfn K (parray_set k w x) ζm (fcode 0 ++ q) r)).
      rewrite -Hes. apply length_arr_split. }
    rewrite arr_rfn_len // arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|].
    iSplitR; [iPureIntro; by apply hole_agree_asarray|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [iSplit; [done|iExact "P"]|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs' Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' [_ P] toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ') "(%Hb & Own & $ & $)"; [done|].
    have Hl' : length (pctx_xset (PAsArray k ty w K) x ob) = k.
    { destruct ob; [|done]. cbn [pctx_xset pctx_bset]. by rewrite decide_True // length_array_to_list. }
    have Ex : parray_set k w (pctx_xset (PAsArray k ty w K) x ob) = pctx_xset K (parray_set k w x) ob.
    { destruct ob; [|done]. cbn [pctx_xset pctx_bset]. rewrite decide_True //. apply parray_set_array_to_list. }
    iModIntro. iExists tπ'. iSplit; [done|].
    cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /asarray_bnode.
    rewrite arr_rfn_len // Ex arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
    iSplit; [done|]. iFrame.
  Qed.

  (** The contents of an opened node: its tokens are framed. *)
  Lemma pctx_gacc_opened (xb: bool) {𝔅 𝔄} (ty: type 𝔄) κo κl (K: pctx 𝔅 𝔄) (lt: lty 𝔅) o v :
    pctx_in_region K = false → pctx_gacc_stmt xb K o v lt → pctx_gacc_stmt xb (POpened ty κo κl K) o v lt.
  Proof.
    iIntros (Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ /= Own".
    rewrite /opened_bnode. iDestruct "Own" as "[Tok Own]".
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. rewrite /pctx_gacc_res /pctx_gcloser /=. iExists G', dh, gh, tπh, bkh, bss. iFrame "G' H P".
    iSplitR; [done|]. iSplitR; [done|]. iSplitR; [done|]. iSplitR; [iPureIntro; by apply hole_agree_opened|]. iSplitR; [iExact "Wf"|].
    iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' Hd Hc Hx) "#Hsm Oks ⧖ G' P toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[%] [//] [//] [//] [//] [//] [//] [//] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπ') "(%Hb & Own & $ & $)"; [by eapply lty_hok_opened|].
    iModIntro. iExists tπ'. iSplit; [done|]. rewrite /= /opened_bnode. iFrame.
  Qed.

  Lemma lty_hok_field {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la)
      (lt: lty 𝔅) :
    lty_hok (GPField L u lb K la) lt → lty_hok K lt.
  Proof. done. Qed.

  (** A field step at a root at a fat position or not: the tail is at a fat position. *)
  Lemma pctx_gacc_field (xb: bool) {𝔅 𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (K: pctx 𝔅 𝔄) (la: hlist lty 𝔄la)
      (lt: lty 𝔅) o v :
    pctx_swf K → ltys_tpmok u la → pctx_tpmok K → pctx_in_region K = false →
    pctx_gacc_stmt xb K o (u && hnilb la && v) lt → pctx_gacc_stmt xb (GPField L u lb K la) o v lt.
  Proof.
    iIntros (HKw Hla HKt Hreg IH bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ Own".
    have Hpx := pctx_rfn_pmeta_get (GPField L u lb K la) x ζm q r HKw (conj Hla HKt) Hpm.
    cbn [pctx_plug pctx_pat pctx_rfn] in Hpx |- *.
    have Hpx0 := Hpx. rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons !(pctx_rfn_rpmeta K) // in Hpx0.
    rewrite ltype_obown_gstruct_field Hpx.
    iDestruct "Own" as (tπsb tπk tπsa bs) "(%Htπ & A & Own & B & Pad)".
    rewrite -(andb_fat_comm u (hnilb la) v).
    iMod (IH with "LFT PROPH UNIQ Wbk Gk G £ Own") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & % & %Hag & #Wf & H & P & #UI & Cl)";
      [intros HH; by rewrite Hreg in HH|done|done|intros HH; by rewrite Hreg in HH|done|done|].
    iModIntro. rewrite /pctx_gacc_res /pctx_gcloser. cbn [pctx_hfat].
    iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_field|]. iSplitR; [iExact "Wf"|].
    iSplitL "H"; [done|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks ⧖ G' P toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq R ob tπh'
      with "[%] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks VS")
      as (tπk') "(%Hb & Own & $ & $)"; [by eapply lty_hok_field|done|].
    rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
    iModIntro.
    iExists (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs). iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /= Hreg. split; intros π.
      - rewrite Htπ /struct_tree /bt_fill /= !fmap_app !fmap_cons /= Hb. done.
      - rewrite Htπ /struct_tree !bt_marks_fill !fmap_app !fmap_cons /= Hbm. done. }
    cbn [pctx_plug pctx_pat pctx_rfn]. rewrite ltype_obown_gstruct_field xset_field papp_sepl papp_sepr.
    cbn [phd ptl].
    rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons !(pctx_rfn_rpmeta K) // xset_rpmeta Hpm' Hpx0.
    iExists tπsb, tπk', tπsa, bs. iSplit; [done|].
    rewrite -(andb_fat_comm u (hnilb la) v). iFrame "Own".
    iSplitL "A"; [iApply (fields_obown_depth_mono with "A"); lia|].
    iSplitL "B"; [iApply (fields_ogbown_depth_mono with "B"); lia|].
    iExact "Pad".
  Qed.

  (** ** Unique borrows

      The node of a unique borrow holds, outside its laters, the inclusions [oincl] of the
      lifetimes kept alive by the opened nodes of its body, and at [o = false] their outer
      tokens ([utok]): those of the frame of the rest of the path ([pctx_ftok]) and those of the
      hole. The body is at [o = true]. *)

  (** The interpretation at [o] is the one in a body with [utok o]. *)
  Lemma ltype_own_ogcp_utok {iv: bool} {𝔄} o v (lt: lty 𝔄) k p r d g tid l :
    ltype_own_ogcp o false v iv lt k p r d g tid l ⊣⊢
      ltype_own_ogcp true false v iv lt k p r d g tid l ∗ utok o lt p.
  Proof.
    destruct o; [by rewrite utok_true right_id|]. rewrite utok_false. apply ltype_own_ogcp_split.
  Qed.

  Lemma hole_bown_utok {iv: bool} {𝔄} bk o v (lt: lty 𝔄) k p r tπh d g tid l :
    hole_bown bk o v iv lt k p r tπh d g tid l ⊣⊢ hole_bown bk true v iv lt k p r tπh d g tid l ∗ utok o lt p.
  Proof.
    destruct k; [|apply ltype_own_ogcp_utok]. rewrite /hole_bown.
    destruct o; [by rewrite utok_true right_id|]. rewrite utok_false. apply ltype_obown_split.
  Qed.

  (** The outer tokens of the opened nodes of the frame of [K] at [o = false]. *)
  Definition pctx_ftok {𝔅 𝔄} (o: bool) (K: pctx 𝔅 𝔄) : iProp Σ :=
    if o then emp%I else otoks (pctx_otoks K).

  Lemma utok_plug {𝔅 𝔄} o (K: pctx 𝔅 𝔄) lt p :
    pctx_no_shr K → utok o (pctx_plug K lt) (pctx_pat K p) ⊣⊢ pctx_ftok o K ∗ utok o lt p.
  Proof.
    intros HK. rewrite /pctx_ftok. destruct o; [by rewrite !utok_true left_id|].
    by rewrite !utok_false lty_otoks_plug // otoks_app.
  Qed.

  (** The open tokens of a list of opened nodes keep the intersection of their lifetimes
      alive. *)
  Lemma otoks_open xs :
    otoks xs ⊢ lft_open (lft_intersect_list xs.*1) (concat xs.*2) ∗
      □ (open_toks (concat xs.*2) -∗ otoks xs).
  Proof.
    induction xs as [|x xs IH].
    - iIntros "_". iSplit; [iApply lft_open_static|]. iIntros "!> _". by rewrite /otoks.
    - rewrite otoks_cons. iIntros "[[T #TG] O]". iDestruct (IH with "O") as "[O #Back]".
      iSplitL; [iApply (lft_open_intersect with "[$T $TG] O")|].
      iIntros "!> Ts". iDestruct (open_toks_app with "Ts") as "[T Ts]".
      iFrame "T TG". by iApply "Back".
  Qed.

  Lemma oincl_plug_elem κ {𝔅 𝔄} (K: pctx 𝔅 𝔄) p κo :
    pctx_no_shr K → κo ∈ pctx_okeys K → oincl κ (pctx_pat K p) -∗ κo ⊑ κ.
  Proof.
    iIntros (HK Hκo) "Oi". iApply (big_sepL_elem_of with "Oi").
    rewrite (pat_okeys_plug K p) // elem_of_app. by left.
  Qed.

  (** The guard for the access to the body of a unique borrow at [κ] above [K], at [o]: it
      gives [@[κ]] (to open the borrow) and [@[pctx_olft K true]] (for the access to the hole of
      [K] in the body); at [o = false], with the outer tokens of the frame of [K]. *)
  Lemma pctx_ubody_guard {𝔅 𝔄} o κ (K: pctx 𝔅 𝔄) p (G: iProp Σ) :
    pctx_no_shr K → Timeless G →
    (G &&{↑NllftG}&&> @[pctx_olft (PUniq κ K) o]) -∗ oincl κ (pctx_pat K p) -∗ G -∗
    pctx_ftok o K -∗
    ∃ G0, ⌜Timeless G0⌝ ∗ G0 ∗ (G0 &&{↑NllftG}&&> G) ∗ (G0 &&{↑NllftG}&&> @[κ]) ∗
      (G0 &&{↑NllftG}&&> @[pctx_olft K true]) ∗ (G0 -∗ G ∗ pctx_ftok o K).
  Proof.
    iIntros (HK ?) "#Gk #Oi G F". rewrite pctx_olft_uniq //.
    destruct o.
    - iExists G. rewrite /pctx_ftok. iFrame "G". iSplit; [done|]. iSplit; [iApply guards_refl|].
      iSplit; [|iSplit; [|by iIntros "$"]].
      + destruct (pctx_fopen K) as [κo|] eqn:Hf.
        * iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
          iApply (oincl_plug_elem with "Oi"); [done|]. by apply pctx_fopen_okeys.
        * iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_l.
      + iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r.
    - rewrite /pctx_ftok. iDestruct (otoks_open with "F") as "[[T #TG] #Back]".
      iExists (G ∗ open_toks (concat (pctx_otoks K).*2))%I. iFrame "G T".
      iSplit; [iPureIntro; apply _|]. iSplit; [iApply guards_weaken_sep_l|].
      iSplit; [|iSplit; [|iIntros "[$ T]"; by iApply "Back"]].
      + destruct (pctx_fopen K) as [κo|] eqn:Hf.
        * iApply guards_transitive; [iApply guards_weaken_sep_r|].
          iApply (guards_transitive with "TG"). iApply llftl_incl_trans; [|iApply (oincl_plug_elem with "Oi")];
            [|done|by apply pctx_fopen_okeys].
          iApply lft_intersect_list_elem_of_incl. by apply pctx_fopen_otoks.
        * iApply guards_transitive; [iApply guards_weaken_sep_l|].
          iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_l.
      + iApply guards_transitive; [|iApply (pctx_olft_true K HK)].
        iApply guards_and_point; [exact: point_prop_llft_alive|by rewrite llftl_tok_inter_and| |].
        * iApply guards_transitive; [iApply guards_weaken_sep_l|].
          iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r.
        * iApply guards_transitive; [iApply guards_weaken_sep_r|done].
  Qed.

  (** The reservation and the metadata of the denotation of a place do not depend on the
      recorded bytes. *)
  Lemma pctx_rfn_rsv_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb ζm q r ζl :
    pctx_swf K → prfn_fit r →
    prfn_rsv (pctx_rfn K x ζm q r) ζl → prfn_rsv (pctx_rfn K (pctx_bset K x o fb) ζm q r) ζl.
  Proof.
    induction K in x, q, r |- *; intros HK Hfit; simpl in HK; try done.
    - cbn [pctx_rfn pctx_bset]. rewrite !prfn_rsv_struct papp_sepl papp_sepr. cbn [phd ptl].
      intros H1. apply pforall_app in H1 as [H1 [H2 H3]]. apply pforall_app.
      split; [done|]. split; [by apply IHK|done].
    - simpl. by apply IHK.
    - cbn [pctx_rfn pctx_bset]. destruct (psum_proj i x) eqn:Hy; [|by rewrite Hy].
      rewrite psum_proj_pinj !prfn_rsv_sum. by apply IHK.
    - cbn [pctx_rfn pctx_bset prfn_rsv]. rewrite ?uniq_bor_current_set ?uniq_bor_thin_ptr_set ?uniq_bor_ξi_set.
      intros [H1 H2]. split; [by apply IHK|].
      eapply uniq_prvar_dep_irrel, proph_dep_weaken; [|exact H2]. done.
    - cbn [pctx_rfn pctx_bset prfn_rsv]. rewrite ?uniq_bor_current_set ?uniq_bor_thin_ptr_set ?uniq_bor_ξi_set.
      intros [H1 H2]. split; [by apply IHK|].
      eapply uniq_prvar_dep_irrel, proph_dep_weaken; [|exact H2]. done.
    - destruct HK as (Hs & _ & HK). cbn [pctx_rfn pctx_bset]. px_len_fix.
      rewrite take_concat_bset drop_concat_bset_l. intros H1.
      apply Forall_app in H1 as [H1 H2]. apply Forall_app. split; [|done].
      have := IHK (take (px_len px (length x)) x) (fcode 0 ++ q) r HK.
      rewrite (pctx_rfn_sstep K (take (px_len px (length x)) x)) //
        (pctx_rfn_sstep K (pctx_bset K (take (px_len px (length x)) x) o fb)) //. naive_solver.
    - destruct HK as (_ & Hs & HK). cbn [pctx_rfn pctx_bset]. px_len_fix.
      rewrite take_concat_bset_r drop_concat_bset. intros H1.
      apply Forall_app in H1 as [H1 H2]. apply Forall_app. split; [done|].
      have := IHK (drop (px_len px (length x)) x) (fcode 1 ++ q) r HK.
      rewrite (pctx_rfn_sstep K (drop (px_len px (length x)) x)) //
        (pctx_rfn_sstep K (pctx_bset K (drop (px_len px (length x)) x) o fb)) //. naive_solver.
    - destruct x as [|x xs]; [done|]. cbn [pctx_rfn pctx_bset prfn_rsv].
      intros [H1 H2]%Forall_cons. apply Forall_cons. split; [by apply IHK|done].
    - destruct HK as [Hs HK]. cbn [pctx_rfn pctx_bset].
      rewrite !array_to_list_parray parray_to_list_set ?pctx_bset_length ?length_array_to_list //.
      intros H1.
      rewrite prfn_rsv_asslice in H1; [|by rewrite length_pctx_rfn // length_array_to_list].
      rewrite prfn_rsv_asslice; [|by rewrite length_pctx_rfn // pctx_bset_length length_array_to_list].
      have := IHK (array_to_list x) (fcode 0 ++ q) r HK.
      rewrite (pctx_rfn_sstep K (array_to_list x)) //
        (pctx_rfn_sstep K (pctx_bset K (array_to_list x) o fb)) //. naive_solver.
    - cbn [pctx_bset]. destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      have Hy' : (pset x.2 i (Some (pctx_bset K y o fb))) -!! i = Some (pctx_bset K y o fb)
        by apply (pset_lookup (F:=λ 𝔄, option (~~𝔄))).
      have Hp' : upat_p (pset x.2 i (Some (pctx_bset K y o fb))) = upat_p x.2
        by apply (upat_p_union_put (UL:=UL) i x); eexists.
      destruct (decide (upat_p x.2 = uf_pat os i)) as [Hp|Hp]; last first.
      { intros _. cbn [pctx_rfn]. rewrite decide_False; [|by rewrite Hp'].
        rewrite /prfn_dummy prfn_rsv_inl /=. split; by intros ???. }
      rewrite (pctx_rfn_union tyl os i w K x y) //.
      rewrite (pctx_rfn_union tyl os i w K (_, pset x.2 i (Some (pctx_bset K y o fb))) (pctx_bset K y o fb));
        [|by rewrite /= Hp'|done].
      cbn [fst snd]. rewrite uentries_rfn_pset !prfn_rsv_union_all. intros H j r0. destruct (decide (j = i)) as [->|Hj].
      + rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). intros [= <-]. apply IHK; [done|done|].
        apply (H i). by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
      + rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //. intros Hr. apply (H j).
        by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
    - by apply IHK.
    - cbn [pctx_rfn pctx_bset]. case_decide as Hl; [|done].
      rewrite !arr_rfn_len ?length_array_to_list // parray_set_array_to_list. intros H1.
      apply arr_split_rsv_l. apply IHK; [done|done|].
      apply arr_split_rsv_r; [by apply pctx_rfn_fit|done].
    - cbn [pctx_rfn pctx_bset prfn_rsv]. intros H1.
      destruct (decide (px_len px 0 < length x)) as [Hk|Hk]; last first.
      { rewrite list_insert_ge //. by apply Nat.nlt_ge. }
      rewrite imap_list_insert. apply Forall_insert; [done|]. cbv beta. rewrite decide_True //.
      apply IHK; [done|done|]. rewrite Forall_lookup in H1. apply (H1 (px_len px 0)).
      rewrite list_lookup_imap (nth_lookup_lt x _ w Hk) /= decide_True //.
  Qed.

  Lemma pctx_rfn_sem_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb ζm q r π :
    pctx_swf K →
    sem_pmeta (prfn_den (pctx_rfn K (pctx_bset K x o fb) ζm q r) π) =
      sem_pmeta (prfn_den (pctx_rfn K x ζm q r) π).
  Proof.
    induction K in x, q, r |- *; intros HK; simpl in HK |- *; try done;
      first [(rewrite papp_sepl papp_sepr /= !pmap_app /=; destruct u; [|done];
              by rewrite !plist_to_list_app_cons IHK)
        |(destruct HK as (Hs & _ & HK); px_len_fix; rewrite take_concat_bset drop_concat_bset_l;
          rewrite (pctx_rfn_sstep K (pctx_bset K (take (px_len px (length x)) x) o fb) _ _ r) //
            (pctx_rfn_sstep K (take (px_len px (length x)) x) _ _ r) //=;
          by rewrite !length_fmap !length_app !length_pctx_rfn // pctx_bset_length)
        |(destruct HK as (_ & Hs & HK); px_len_fix; rewrite take_concat_bset_r drop_concat_bset;
          rewrite (pctx_rfn_sstep K (pctx_bset K (drop (px_len px (length x)) x) o fb) _ _ r) //
            (pctx_rfn_sstep K (drop (px_len px (length x)) x) _ _ r) //=;
          by rewrite !length_fmap !length_app !length_pctx_rfn // pctx_bset_length)
        |(destruct x; [done|]; by rewrite /= !length_fmap)
        |(destruct (psum_proj _ x); [by rewrite psum_proj_pinj|done])
        |(destruct (x.2 -!! _); [by rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄)))|done])
        |by rewrite ?length_fmap !length_imap length_insert
        |by apply IHK
        |idtac].
    rewrite !length_fmap !length_arr_rfn. case_decide; [by rewrite length_array_to_list H|done].
  Qed.

  Lemma pctx_rfn_xset_facts {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ob ζm q (r r': prfn 𝔅) :
    pctx_swf K → pctx_tpmok K → prfn_fit r → prfn_pmeta r' = prfn_pmeta r →
    (∀ ζl ζl', (prfn_rsv r ζl → prfn_rsv r' (ζl ++ ζl')) →
      prfn_rsv (pctx_rfn K x ζm q r) ζl → prfn_rsv (pctx_rfn K (pctx_xset K x ob) ζm q r') (ζl ++ ζl')) ∧
    prfn_pmeta (pctx_rfn K (pctx_xset K x ob) ζm q r') = prfn_pmeta (pctx_rfn K x ζm q r) ∧
    (∀ π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π) →
      sem_pmeta (prfn_den (pctx_rfn K (pctx_xset K x ob) ζm q r') π) =
        sem_pmeta (prfn_den (pctx_rfn K x ζm q r) π)).
  Proof.
    intros Hw Ht Hfit Hpm. split_and!.
    - intros ζl ζl' Hr H. eapply (pctx_rfn_rsv_mono K _ _ _ r r' ζl (ζl ++ ζl')); [done|done|set_solver|exact Hr|].
      destruct ob; [by apply pctx_rfn_rsv_bset|done].
    - by rewrite !pctx_rfn_rpmeta // xset_rpmeta Hpm.
    - intros π Hs. rewrite (pctx_rfn_sem K _ _ _ r r') //.
      destruct ob; [by apply pctx_rfn_sem_bset|done].
  Qed.

  (** The result of the access to the hole of [K] in the referent of a unique borrow at [κ],
      from the referent in [Uniq] mode: the closer gives back the referent, with the inclusions
      of the new pattern of the body ([oincl]). *)
  Definition pctx_uacc_res (xb: bool) {𝔅 𝔄} (o: bool) (κ: lft) (ξi: positive) (K: pctx 𝔅 𝔄) (lt: lty 𝔅)
      (p: lpat) (r: prfn 𝔅) (x: ~~𝔄) (ζm: blk_map) (q: lpath) (d g: nat) (tid: thread_id)
      (l: thin_ptr) (E: coPset) (G: iProp Σ) : iProp Σ :=
    ∃ (G': iProp Σ) dh gh tπh bkh bss, ⌜Timeless G'⌝ ∗ G' ∗ (G' &&{↑NllftG}&&> G) ∗
      ⌜dh + pctx_dlev K ≤ d ∧ gh ≤ g ∧ pctx_in K x⌝ ∗
      ⌜hole_agree K x r tπh⌝ ∗ hole_bk xb (pctx_hfat K true) bkh ∗ hole_bown bkh o (pctx_hfat K true) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) p r tπh dh gh tid
        (pctx_thin_ptr K (lty_size lt) x l) ∗
      pctx_bptrs K (lty_size lt) x l bss ∗ pctx_uincl K lt ∗
      ∀ (lt': lty 𝔅) p' r' dh' gh' dn gn ζl' (qq: Qp) (R: iProp Σ) ob tπh',
        ⌜lty_hok (PUniq κ K) lt'⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗ ⌜lty_size lt' = lty_size lt⌝ -∗
        ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' (ζl ++ ζl')⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗
        ⌜lty_rok lt' p' r'⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
        ⌜d ≤ dn ∧ g ≤ gn ∧ dh' + pctx_dlev K ≤ dn ∧ gh' ≤ gn⌝ -∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) ob r r' tπh tπh'⌝ -∗ ⌜hole_xcond xb K lt r lt' r' p'⌝ -∗
        ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
        (⌜pat_blk_lfts p' ⊆ pat_blk_lfts p ∧ pat_okeys p' ⊆ pat_okeys p⌝ ∨
          pat_mix (κ :: pctx_ulfts K) p p') -∗
        ⧖(S dn `max` gn) -∗ G' -∗ pctx_bptrs K (lty_size lt) x l bss -∗ qq:+[ζl'] -∗
        (qq:+[ζl'] ={E}=∗ hole_bown bkh o (pctx_hfat K true) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) p'
            r' tπh' dh' gh' tid (pctx_thin_ptr K (lty_size lt) x l) ∗ R) ={E}=∗
        ltype_own_ogcp o false false false (pctx_plug K lt') (Uniq κ ξi) (pctx_pat K p')
          (pctx_rfn K (pctx_xset K x ob) ζm q r') dn gn tid l ∗ oincl κ (pctx_pat K p') ∗ G ∗ R.

  (** The access to the hole of [K] in the referent (compound) of a unique borrow at [κ]: the
      borrow is opened with half of the guard, its contents are run with the other half,
      which is then used for the access to the hole inside the node, at [o = true]. At
      [o = false] the outer tokens of the frame join the guard ([pctx_ubody_guard]) and those
      of the hole go to the hole; the closer splits them back. *)
  Lemma pctx_acc_ubody (xb: bool) {𝔅 𝔄} o κ ξi (K: pctx 𝔅 𝔄) (lt: lty 𝔅) p r x ζm q d g tid l E G :
    pctx_no_shr K → pctx_nonempty K → lty_uok URoot (pctx_plug K lt) → PctxSwf K →
    pctx_gacc_stmt xb K true true lt → lazyE ⊆ E → Timeless G →
    prfn_pmeta r = syn_pmeta (pctx_get K x) → ptr_valid_range l (syn_vbsize x) →
    prfn_lshape lt r → hole_xpre xb K lt p →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft (PUniq κ K) o]) -∗ G -∗
    £(1 + pctx_acc_cred K 0 d) -∗ oincl κ (pctx_pat K p) -∗
    κ ⊑ ty_lft (lty_fold (pctx_plug K lt)) -∗
    ltype_own_ogcp o false false false (pctx_plug K lt) (Uniq κ ξi) (pctx_pat K p) (pctx_rfn K x ζm q r)
      d g tid l ={E}=∗
    pctx_uacc_res xb o κ ξi K lt p r x ζm q d g tid l E G.
  Proof.
    iIntros (HKn0 HK HKs HKn IH HE HG Hpm0 Hv Hlsh Hxp) "#LFT #PROPH #UNIQ #Gk G [£1 £] #Oi #Incl C".
    have Hw := pctx_swf_c K HKn. have Ht := pctx_tpmok_c K HKn.
    rewrite ltype_own_cp_uniq_plug // utok_plug //. iDestruct "C" as "[[%Hufeq C] [F U]]".
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iDestruct (pctx_ubody_guard o κ K p G HKn0 HG with "Gk Oi G F")
      as (G0) "(%HG0 & G0 & #G0G & #G0κ & #G0K & Back0)".
    iMod (fractional.frac_split_guard_in_half NllftG G0 G0 with "G0 []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Gh G0κ"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold (pctx_plug K lt))])%I as "#Hty".
    { iApply (guards_transitive with "Hκ Incl"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_olft K true])%I as "#Hu".
    { iApply (guards_transitive with "Gh G0K"). }
    iMod (cpd_rebody_gen with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %tπ0 & _ & N)"; [done|].
    iPoseProof bk_wf_nil as "W0".
    iMod (IH [] with "LFT PROPH UNIQ W0 Hu H2 £ N") as (G' dh gh tπh bkh bss) "(% & G' & #G'G & %Hdh & %Hag & #Wf & H & P & #UI & Cl)";
      [by intros|done|done|done|done|done|].
    have Hpm2 : ∀ r1, prfn_pmeta r1 = prfn_pmeta r →
      prfn_pmeta (pctx_rfn K x ζm q r1) = syn_pmeta x.
    { intros r1 Hr1. apply pctx_rfn_pmeta_get; [done|done|]. by rewrite Hr1. }
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|].
    iSplitR. { iApply (guards_transitive with "G'G"). iApply (guards_transitive with "Gh G0G"). }
    iSplitR.
    { iPureIntro. destruct Hdh as (? & ? & ?). by split_and!. }
    iSplitR; [done|]. iSplitR; [iExact "Wf"|].
    iSplitL "H U"; [rewrite (hole_bown_utok _ o); iFrame|]. iSplitL "P"; [done|]. iSplitR; [iExact "UI"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks #⧖ G' P toks VS".
    destruct (pctx_rfn_xset_facts K x ob ζm q r r' Hw Ht (rshape_ok_fit _ _ Hlsh) Hpm')
      as (Hxr & Hxpm & Hxs).
    have Hv' : ptr_valid_range l (syn_vbsize (prfn_wit (pctx_rfn K (pctx_xset K x ob) ζm q r'))).
    { rewrite (syn_vbsize_pmeta _ (prfn_wit (pctx_rfn K x ζm q r)) Hxpm).
      by rewrite (pctx_rfn_vbsize K x ζm q r Hw Ht Hpm0). }
    have Hs' : lty_uok URoot (pctx_plug K lt') by eapply lty_uok_plug_change.
    iAssert (▷ pat_ok κp (pctx_pat K p'))%I as "#Ok'".
    { iDestruct "Oks" as "[[%Hsub _]|#Mix]".
      - iNext. iApply (pat_ok_sub with "Ok"). by apply pat_blk_lfts_plug_mono.
      - iNext. iApply (pat_mix_plug with "Inclp Ok Mix"). }
    iAssert (oincl κ (pctx_pat K p'))%I as "#Oi'".
    { iDestruct "Oks" as "[[_ %Hsub]|#Mix]".
      - by iApply (oincl_plug_sub with "Oi").
      - by iApply (oincl_plug_mix with "Oi Mix"). }
    iAssert (⌜pat_blk_lfts p' ⊆ pat_blk_lfts p ∧ pat_okeys p' ⊆ pat_okeys p⌝ ∨
      pat_mix (pctx_ulfts K) p p')%I with "[Oks]" as "Oks".
    { iDestruct "Oks" as "[$|Mix]". iRight. by iApply pat_mix_tail. }
    have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
    iAssert (⟨π, sem_pmeta (prfn_den (pctx_rfn K (pctx_xset K x ob) ζm q r') π) =
      sem_pmeta (prfn_den (pctx_rfn K x ζm q r) π)⟩)%I as "#Hsm'".
    { iApply (proph_obs_impl with "Hsm")=> π. apply Hxs. }
    iMod ("Close" $! (ltype_obown true false true false (pctx_plug K lt') 0) (pctx_pat K p')
      (pctx_rfn K (pctx_xset K x ob) ζm q r') dn gn ζl' qq
      (fractional.half γh ∗ R ∗ utok o lt' p')%I with "[%] [%] Hsm' toks [VS G' P Oks Cl]")
      as "(C' & H1 & H2 & $ & U')".
    { intros ζl. apply Hxr, Hr. }
    { done. }
    { iIntros "toks".
      iMod ("Cl" $! lt' p' r' dh' gh' dn gn ζl' qq (R ∗ utok o lt' p')%I ob tπh'
        with "[%] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks ⧖ G' P toks [VS]") as (tπ0') "(_ & N' & $ & $)";
        [by eapply lty_hok_gukpos|done|..].
      { iIntros "toks". iMod ("VS" with "toks") as "[H $]". iModIntro.
        iDestruct (hole_bown_utok with "H") as "[$ $]". }
      iMod (ltype_bown_obs_keep _ URoot with "[] N'") as "(#Hb & %Hbd & N')";
        [done|by apply lty_uok_bok|apply lty_rok_plug; [done|done|done]|..].
      { iApply (prfn_mobs_change with "Hsm' Mo"). done. }
      iModIntro. iExists tπ0'. iFrame "Hb". iSplitR; [done|]. iSplitR; [done|].
      iNext. rewrite -Hf'.
      iApply (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok' ⧖ Hb N'");
        [by apply lty_is_cpd_plug_nonempty'|
         right; split; [exact Hs'|]; eapply cpd_meta_change; last (by rewrite Hf'); done]. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G0"; [done|].
    iDestruct ("Back0" with "G0") as "[$ F]".
    iModIntro. iFrame "Oi'". rewrite ltype_own_cp_uniq_plug // utok_plug // Hf'. iFrame "C' F U'".
    iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot).
  Qed.

  (** The hole is the whole referent of a unique borrow. *)
  Lemma pctx_acc_uniq_hole (xb: bool) {𝔅} κ (lt: lty 𝔅) o : pctx_gacc_stmt xb (PUniq κ PHole) o false lt.
  Proof.
    iIntros (bk iv m p r x ζm q tπ d g tid l E G Hbk ?? Hpm _ Hlsh Hxp) "_ _ _ #Wbk #Gk G £ /=".
    iIntros "(%tπ' & Pt & %Hvr & #Vp & ⧗ & #TIME & [#Oi U] & N)".
    simpl in Hpm. rewrite Hpm.
    iDestruct (lc_weaken m with "£") as "£"; [rewrite /pctx_acc_cred /=; nia|].
    iMod (lc_fupd_elim_laterN with "£ N") as "(#Incl & %d' & %g' & %Hle & C)".
    iDestruct (uown_t_own with "C") as "C".
    iDestruct "Pt" as (bs0) "[%Htπ Cell]".
    iModIntro. iExists G, d', g', tπ', [], [(bk, bs0)]. iSplitR; [done|]. iSplitL "G"; [done|].
    iSplitR; [iApply guards_refl|]. iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; apply hole_agree_uniq, hole_agree_hole|]. iSplitR; [iSplit; [done|by iSplit]|].
    iSplitL "C U"; [rewrite /= ltype_own_gcp_uniq (ltype_own_ogcp_utok o); iFrame|]. iSplitL "Cell".
    { iFrame "Wbk Cell". iSplit; [|iSplit; [|done]].
      - iPureIntro. split; [|exact (ty_vvalid_vsized _ _ _ Hvr)].
        apply (ty_vvalid_vbsize (lty_fold lt)).
        erewrite ty_vvalid_pmeta; [exact Hvr|]. by rewrite -Hpm.
      - by iApply (vptr_ok_pmeta_wand with "Vp"). }
    iSplitR; [iExact "Incl"|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) _ _)
      "_ Oks _ G (_ & Cell & _ & _) toks VS".
    iAssert (oincl κ p')%I as "#Oi'".
    { iDestruct "Oks" as "[[_ %Ho]|Mix]";
        [by iApply (oincl_sub with "Oi")|by iApply (oincl_mix with "Oi Mix")]. }
    iMod ("VS" with "toks") as "[C $]". iFrame "G". iModIntro.
    iEval (rewrite /= ltype_own_gcp_uniq (ltype_own_ogcp_utok o)) in "C". iDestruct "C" as "[C U]".
    iDestruct (own_uown_t with "C") as (tπ'') "[%Hd C]".
    have Ex : pctx_xset (PUniq κ PHole) x ob = x.
    { destruct ob; [apply uniq_bor_set_current_id|done]. }
    rewrite Ex. iExists tπ. iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /=. by split. }
    rewrite /= /uniq_bnodeb Hf Hpm' Hpm. iFrame "⧗ TIME Oi' U". iExists tπ''.
    iSplitL "Cell"; [iExists bs0; by iFrame|]. iSplit.
    { iPureIntro. erewrite ty_vvalid_pmeta; [exact Hvr|]. by rewrite /prfn_pmeta in Hpm'. }
    iSplit; [iApply (vptr_ok_pmeta_wand with "Vp"); by rewrite /prfn_pmeta in Hpm'|].
    iApply bi.laterN_intro.
    iFrame "Incl". iExists dh', gh'. iFrame "C". iPureIntro. simpl in *. lia.
  Qed.

  (** The hole is below a unique borrow whose referent is compound ([pctx_acc_ubody]). *)
  Lemma pctx_acc_uniq_cpd (xb: bool) {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') (lt: lty 𝔅) o :
    pctx_no_shr K → pctx_nonempty K → lty_uok URoot (pctx_plug K lt) → PctxSwf K →
    pctx_gacc_stmt xb K true true lt → pctx_gacc_stmt xb (PUniq κ K) o false lt.
  Proof.
    iIntros (HKn0 HK HKs HKn IH bk iv m p r x ζm q tπ d g tid l E G Hbk HE ? Hpm0 _ Hlsh Hxp) "#LFT #PROPH #UNIQ #Wbk #Gk G £ /=".
    iIntros "(%tπ' & Pt & %Hvr & #Vp & ⧗ & #TIME & [#Oi U] & N)".
    have Hw := pctx_swf_c K HKn. have Ht := pctx_tpmok_c K HKn.
    iDestruct (lc_weaken (m + d) with "£") as "[£m £]"; [rewrite /pctx_acc_cred /=; lia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & %d' & %g' & %Hle & C)".
    iDestruct (uown_t_own with "C") as "C".
    iDestruct (lc_weaken (1 + pctx_acc_cred K 0 d') with "£") as "£";
      [have := pctx_acc_cred_le K 0 d'; lia|].
    have Hpm2 : ∀ ob r1, prfn_pmeta r1 = prfn_pmeta r →
      prfn_pmeta (pctx_rfn K (pctx_xset K (uniq_bor_current x) ob) ζm (false :: q) r1) =
        syn_pmeta (uniq_bor_current x).
    { intros ob r1 Hr1. rewrite pctx_rfn_rpmeta // xset_rpmeta Hr1 -(pctx_rfn_rpmeta K (uniq_bor_current x) ζm (false :: q) r) //.
      by apply pctx_rfn_pmeta_get. }
    have Hpm1 := Hpm2 None r eq_refl. cbn [pctx_xset] in Hpm1.
    have Hvx : ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)).
    { apply (ty_vvalid_vbsize (lty_fold (pctx_plug K lt))).
      erewrite ty_vvalid_pmeta; [exact Hvr|]. by rewrite -Hpm1. }
    iMod (pctx_acc_ubody xb o κ (uniq_bor_ξi x) K lt p r (uniq_bor_current x) ζm (false :: q) d' g' tid
      (uniq_bor_thin_ptr x) E G with "LFT PROPH UNIQ Gk G £ Oi Incl [C U]")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & %Hdh & %Hag & #Wf & H & P & #UI & Cl)";
      [done..|rewrite (ltype_own_ogcp_utok o); iFrame|].
    destruct Hdh as (? & ? & ?).
    iDestruct "Pt" as (bs0) "[%Htπ Cell]".
    iModIntro. iExists G', dh, gh, tπh, bkh, ((bk, bs0) :: bss). iSplitR; [done|]. iSplitL "G'"; [done|].
    iSplitR; [done|].
    iSplitR; [iPureIntro; simpl in *; destruct_and!; split_and!; try lia; done|]. iSplitR; [iPureIntro; by apply hole_agree_uniq|]. iSplitR; [iExact "Wf"|].
    rewrite /pctx_gcloser /= pctx_kind_nonempty //. iSplitL "H"; [done|].
    iSplitL "Cell P".
    { rewrite Hpm1. iFrame "Wbk Cell P".
      iSplit; [iPureIntro; split; [done|exact (ty_vvalid_vsized _ _ _ Hvr)]|].
      by iApply (vptr_ok_pmeta_wand _ _ _ Hpm1 with "Vp"). }
    iSplitR; [by rewrite pctx_uincl_uniq|].
    iIntros (lt' p' r' dh' gh' dn gn ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ? & ?) Hc Hx)
      "#Hsm Oks #⧖ G' (_ & Cell & _ & _ & P) toks VS".
    iMod ("Cl" $! lt' p' r' dh' gh' (pred dn) gn ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks [] G' P toks VS") as "(C & #Oi' & $ & $)";
      [simpl in *; lia|..].
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iDestruct (ltype_own_ogcp_utok with "C") as "[C U]".
    iDestruct (own_uown_t with "C") as (tπ'') "[%Hd C]".
    have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
    iModIntro. rewrite xset_uniq. iExists tπ. iSplit.
    { iPureIntro. rewrite /pctx_rbytes /pctx_rmarks /=. by split. }
    rewrite /= /uniq_bnodeb uniq_bor_current_set uniq_bor_thin_ptr_set uniq_bor_ξi_set Hf' Hpm2 //.
    iFrame "⧗ TIME Oi' U". iExists tπ''.
    iSplitL "Cell"; [iExists bs0; by iFrame|]. iSplit.
    { iPureIntro. erewrite ty_vvalid_pmeta; [exact Hvr|].
      rewrite /prfn_pmeta in Hpm2 Hpm1. by rewrite (Hpm2 ob r') ?Hpm1. }
    iSplit.
    { iApply (vptr_ok_pmeta_wand with "Vp"). rewrite /prfn_pmeta in Hpm2 Hpm1. by rewrite (Hpm2 ob r') ?Hpm1. }
    iApply bi.laterN_intro.
    iFrame "Incl". iExists (pred dn), gn. iSplit; [iPureIntro; lia|]. iFrame "C".
  Qed.

  Lemma pctx_gacc_reg' (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) o v :
    hole_xhook xb → pctx_swf K → pctx_tpmok K → pctx_in_region K → pctx_gacc_stmt xb K o v lt.
  Proof. intros. have ? : PctxSwf K by split. by apply pctx_gacc_reg. Qed.

  (** The access of mode [xb], given the exchange of the hole in a region ([hole_xhook]). *)
  Lemma pctx_gacc_gen (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    hole_xhook xb → pctx_no_shr K → PctxSwf K → pctx_uok K lt → ∀ o v, pctx_gacc_stmt xb K o v lt.
  Proof.
    intros Hk HK [Hw Ht]. revert HK Hw Ht.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' bo n K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s n Hn ty K IH|𝔅 𝔄u UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH];
      intros HK Hw Ht Hu o v;
      (lazymatch goal with |- pctx_gacc_stmt _ ?K' _ _ _ =>
        destruct (pctx_in_region K') eqn:Hro; [apply pctx_gacc_reg'; [done|done|done|by rewrite Hro]|] end);
      cbn [pctx_no_shr pctx_swf pctx_tpmok pctx_in_region] in HK, Hw, Ht, Hro; try done.
    - destruct Ht as [Hla Ht]. apply pctx_gacc_field; [done|done|done|done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|].
      destruct (pctx_in_region K) eqn:Hr.
      + have ? : PctxSwf K by split. exact (pctx_gacc_own_reg xb bo n K lt o Hk (Is_true_eq_left _ Hr)).
      + apply pctx_acc_own; [done|done|done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|]. apply pctx_acc_sum; [done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|]. destruct Hu as [Hu1 Hu].
      destruct K; [apply pctx_acc_uniq_hole| | | | |done|done| | | | | | | | ]; (* (one per case: a failing apply takes minutes) *)
        (apply pctx_acc_uniq_cpd; [done|done|done|by split|by apply IH]).
    - apply pctx_gacc_nonfat; [by intros|done|]. destruct Hw as (?&?&Hw).
      apply pctx_acc_concat_l; [..|by apply IH]; done.
    - apply pctx_gacc_nonfat; [by intros|done|]. destruct Hw as (?&?&Hw).
      apply pctx_acc_concat_r; [..|by apply IH]; done.
    - apply pctx_gacc_nonfat; [by intros|done|]. apply pctx_acc_elem; [done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|]. destruct Hw as (?&Hw).
      apply pctx_acc_asslice; [..|by apply IH]; done.
    - apply pctx_gacc_nonfat; [by intros|done|]. destruct Ht as [_ Ht].
      apply pctx_acc_union; [done|done|done|by apply IH].
    - apply pctx_gacc_opened; [done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|]. apply pctx_acc_asarray; [done|by apply IH].
    - apply pctx_gacc_nonfat; [by intros|done|]. apply pctx_acc_sliceat; [done|by apply IH].
  Qed.

  Lemma pctx_gacc_m (xb: bool) {iv: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxSwf K} (lt: lty 𝔅) o v m p r x ζm q tπ d g tid l E G :
    hole_xhook xb → pctx_uok K lt → lazyE ⊆ E → Timeless G →
    prfn_pmeta r = syn_pmeta (pctx_get K x) → (pctx_in_region K → ptr_valid_range l (syn_vbsize x)) →
    prfn_lshape lt r → hole_xpre xb K lt p →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft K o]) -∗ G -∗
    £(pctx_acc_cred K m d) -∗
    ltype_obown o false v iv (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ d g tid l ={E}=∗
    pctx_gacc_res xb K [] o v iv lt m p r x ζm q tπ d g tid l E G.
  Proof.
    rename select (PctxNoShr K) into HK. rename select (PctxSwf K) into HW.
    intros Hk Hu ??????. iIntros "LFT PROPH UNIQ". iPoseProof bk_wf_nil as "W0".
    iApply (pctx_gacc_gen xb K lt Hk HK HW Hu o v with "LFT PROPH UNIQ W0"); done.
  Qed.

End pctx_acc.

(** [hole_xok K lt lt' R] for places without enums at any variant: by [xexcl_solve] at every
    length, or at the length at which [K] sees the hole. *)
Ltac hole_rxok_solve :=
  try (unfold hole_xcond; cbn beta iota);
  first [solve [apply hole_rxok_of_eq; [simpl; tauto|simpl; tauto|xexcl_solve]] |
    solve [apply hole_rxok_of_nil; intros ?; slty_excl_nil]].

Ltac hole_xok_solve :=
  first [solve [apply hole_xok_of_eq; [simpl; tauto|simpl; tauto|xexcl_solve]] |
    solve [let H := fresh in intros H _ ?? ?? _ _; clear H;
      rewrite !slty_vexcl_static; [|simpl; tauto..];
      lazymatch goal with |- slty_excl ?m _ = slty_excl ?m _ => destruct m; slty_excl_nil end]].


(** * Places rooted at a value

  The root of a place rooted at a value ([typing/vplace.v]) is the [nval] of its root
  pointer ([lty_vown], in [Owned 0] mode), at depths below the depth [D] of the receipt of
  the place. A root owned pointer is kept in the form of a place rooted at an owned location
  ([place_own.v]): its pointee at depths [d, g] with [S d ≤ D] and [g ≤ D], with the facts and
  the block of [own_ty] at the value of the pointee ([oroot_ok], [oroot_fr]; a fat pointer for
  a slice, [slice_own_place.v]). The access to the
  hole of a context [K] whose first step is the root pointer ([vroot_bacc_gen_olft]) is the
  access of [pctx_gacc] (at [o = false]) to the hole of the rest of [K] (for a root owned
  pointer), or opens the root unique borrow and its contents as [pctx_gacc] does for a nested
  one. *)

Section vroot.
  Context `{!typeG Σ}.

  Lemma rleaf_bown_sized {𝔄} `{!Sized 𝔄} c m (ty: type 𝔄) p r bπ d g tid l :
    rleaf_bown c m ty p r bπ d g tid l ⊣⊢ leaf_bown c m ty p r bπ d g tid l.
  Proof.
    have Hof : ∀ lr, rofty_rel_b m ty lr bπ d g tid l ⊣⊢ ofty_rel_b m ty lr bπ d g tid l.
    { intros lr. rewrite /rofty_rel_b /ofty_rel_bb. iSplit.
      - iIntros "(%x & %fbs & R & _ & % & O)". iExists x, fbs. rewrite rofty_owned_at_sized. by iFrame.
      - iIntros "(%x & %fbs & R & % & O)". iExists x, fbs.
        rewrite rofty_owned_at_sized !(syn_pmeta_sized _ sized). by iFrame. }
    have Hbl : ∀ α lr, uniq_blocked_fat_owned_b m ty α lr bπ tid l ⊣⊢ uniq_blocked_owned_b m ty α lr bπ tid l.
    { intros α lr. rewrite /uniq_blocked_fat_owned_b /uniq_blocked_owned_b.
      setoid_rewrite rfbytes_at_sized. setoid_rewrite place_rfn_mobs_sized_sep.
      have Hsz: ∀ φ: Prop, (⌜φ ∧ syn_sized 𝔄⌝ : iProp Σ) ⊣⊢ ⌜φ⌝.
      { intros φ. iSplit; iPureIntro; [by intros [??]|intros ?; split; [done|exact sized]]. }
      setoid_rewrite Hsz. by setoid_rewrite (syn_vbsize_sized (place_rfn_wit lr) sized). }
    destruct r as [lr|]; [|done]. rewrite /rleaf_bown /leaf_bownb.
    destruct p; try (by rewrite Hof); destruct c; try (by rewrite Hof).
    - apply Hbl.
    - (* By hand: [setoid_rewrite] under the existentials is slow here. *)
      rewrite /rshr_blocked_owned_b /shr_blocked_owned_bb. iSplit.
      + iIntros "(%x & %fbs & R & _ & %Hb & [%Hl O] & B & S & C)". iExists x, fbs.
        iEval (rewrite rofty_owned_at_sized) in "C". iEval (rewrite vbytes_xgrd_sized) in "B".
        rewrite syn_vbsize_sized in Hl; [|exact sized]. iFrame. iPureIntro.
        split; [done|]. split; [exact sized|done].
      + iIntros "(%x & %fbs & R & %Hb & [[%Hs %Hl] O] & B & S & C)". iExists x, fbs.
        iEval (rewrite -rofty_owned_at_sized) in "C". iEval (rewrite -vbytes_xgrd_sized) in "B".
        rewrite syn_vbsize_sized; [|exact sized]. rewrite !(syn_pmeta_sized _ sized). by iFrame.
  Qed.

  Lemma fields_bnode_hmap_lastb {𝔅l}
      (f: ∀ 𝔅, bool → lty 𝔅 → lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (lts: hlist lty 𝔅l) offsets ps rs tπs d g tid l :
    hlast_prop (λ 𝔅 lt, ∀ p r tπ d g tid l, f 𝔅 true lt p r tπ d g tid l ⊣⊢ f 𝔅 false lt p r tπ d g tid l) lts →
    fields_bnode offsets (hmap_lastb f true lts) ps rs tπs d g tid l ⊣⊢
      fields_bnode offsets (hmap (λ 𝔅, f 𝔅 false) lts) ps rs tπs d g tid l.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH] in offsets, ps, rs, tπs |- *; [done|]. intros H.
    destruct offsets as [|o offsets], tπs as [|tπ tπs]; [done|done|done|]. destruct lts as [|𝔅' 𝔅l' lt' lts'].
    - simpl in *. by rewrite H.
    - change (fields_bnode (o :: offsets) (f 𝔅 false lt +:: hmap_lastb f true (lt' +:: lts')) ps rs
        (tπ :: tπs) d g tid l ⊣⊢ fields_bnode (o :: offsets) (f 𝔅 false lt +:: hmap (λ 𝔅, f 𝔅 false) (lt' +:: lts'))
        ps rs (tπ :: tπs) d g tid l).
      cbn [fields_bnode]. rewrite IH //.
  Qed.

  Lemma ltype_obown_sized {iv: bool} {o 𝔄} `{!Sized 𝔄} c v (lt: lty 𝔄) m p r tπ d g tid l :
    ltype_obown o c v iv lt m p r tπ d g tid l ⊣⊢ ltype_obown o c false iv lt m p r tπ d g tid l.
  Proof.
    destruct v; [|done]. revert iv c m p r tπ d g tid l.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH|𝔄 ltc α IHc| | | | | | | | | |𝔄l UL tyl i lt IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros iv c m p r tπ d g tid l; try done;
      try (simpl; rewrite /bleaf; by setoid_rewrite rleaf_bown_sized).
    - (* struct *)
      simpl. rewrite /struct_bnodeb. destruct r as [|rs]; [done|].
      destruct u; last first.
      { by rewrite (hmap_lastb_const (λ _ lt, ltype_obown o c false iv lt m)). }
      setoid_rewrite (fields_bnode_hmap_lastb (λ _ b lt, ltype_obown o c b iv lt m)); [by rewrite (hmap_lastb_const (λ _ lt, ltype_obown o c false iv lt m))|].
      eapply hlast_prop_impl2; [|exact IH|by apply (tstruct_last_sized L)].
      intros 𝔅 lt H Hz p' r' tπ' d' g' tid' l'. have ? : Sized 𝔅 := Hz. by apply H.
    - (* ShrBlocked *)
      simpl. destruct (lty_ofty ltc); [rewrite /bleaf; by setoid_rewrite rleaf_bown_sized|].
      destruct c.
      + iSplit; iIntros "[_ $]"; iPureIntro; by left.
      + by apply shrblk_bnode_sized_b.
    - (* opened *)
      simpl. destruct c; [by rewrite /opened_cbnode IHo|]. rewrite /opened_bnode. destruct p; try done. by rewrite IHo.
    - (* MaybeMoved *)
      rewrite !ltype_obown_maybe_moved. apply bi.exist_proper=> b. apply bi.sep_proper; [done|].
      destruct b; [by apply IHMo|by apply IHMm].
  Qed.

  Definition vroot_own {𝔄} (lt: lty 𝔄) : prfn 𝔄 → nat → thread_id → val → iProp Σ :=
    match lt in lty 𝔄 return prfn 𝔄 → nat → thread_id → val → iProp Σ with
    | OwnPtrLty n lt' => λ r D tid v, match r with
        | inr (l, bs, r') => ∃ d g, ⌜v = MLitV (ptr_value l (prfn_pmeta r'))⌝ ∗
            ⌜oroot_ok l (prfn_wit r')⌝ ∗ vptr_ok l (prfn_wit r') ∗ ⌜S d ≤ D ∧ g ≤ D⌝ ∗
            oroot_fr n (prfn_wit r') l ∗
            vroot_bown lt' r' bs d g tid l
        | inl _ => False
        end
    | lt' => λ r D tid v, ∃ d g, ⌜d ≤ D ∧ g ≤ D⌝ ∗ lty_vown lt' r d g tid v
    end%I.

  Lemma vroot_bown_grfn_pmeta {𝔄} (lt: lty 𝔄) x ζm q bs d g tid l :
    vroot_bown lt (lty_rfn lt x ζm q) bs d g tid l -∗ ⌜prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x⌝.
  Proof. iIntros "H". iApply ltype_own_grfn_pmeta. by iApply vroot_bown_vown. Qed.

  (** ** The root box of a place rooted at an owned pointer, at byte trees

      The pointee of the root owned pointer ([vroot_bown]) opened at the hole of an owned path
      [K]: the hole at its tree and the rest ([vroot_bframe]: the frame of [K] at a root tree
      pinned to the bytes [bs] of the box value, with the mask plug law of the region and the
      metadata [pm] of the hole, that of its value). A
      change of the hole writes the bytes of [ob = Some fb] into [bs] in the region
      ([vroot_xbytes]). *)
  Definition vroot_bframe {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (pm: ptr_meta) (x: ~~𝔄) (ζm: blk_map)
      (r: prfn 𝔅) (tπh: proph btree) (Xh: option nat → list nat) (bkh: bkend) (bs: list fbyte) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ tπ, ⌜∀ π, bt_bytes (tπ π) = prfn_breg (pctx_rfn K x ζm [] r) bs π⌝ ∗
      ⌜∀ π, bmark_ok (bt_marks (tπ π)) bs⌝ ∗ ⌜pctx_mplug K x ζm [] r pm (length bs) tπh⌝ ∗
      ⌜pm = syn_pmeta (pctx_get K x)⌝ ∗
      pctx_obgown false true false K n pm 1 x ζm [] r tπh Xh bkh tπ d g tid l.

  Definition vroot_xbytes {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (ob: option (list fbyte))
      (bs: list fbyte) : list fbyte :=
    if pctx_in_region K then match ob with Some fb => list_inserts (pctx_hole_offset K x) fb bs | None => bs end
    else bs.

  Lemma vroot_bframe_x {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ pctx_obgownx false true false K n pm 1 x ζm [] r tπh Xh bkh d g tid l.
  Proof. iIntros "(%tπ & _ & _ & _ & _ & F)". by iExists tπ. Qed.

  Lemma vroot_bframe_in {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗ ⌜pctx_in K x⌝.
  Proof. rewrite vroot_bframe_x. apply pctx_obgownx_in. Qed.
  Lemma vroot_bframe_mode_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗ ⌜pctx_mode K 0 ≤ d⌝.
  Proof. rewrite vroot_bframe_x. apply pctx_obgownx_mode_le. Qed.
  Lemma vroot_bframe_hfat_kind {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗
    ⌜pctx_fat K true = false → pctx_hfat K true = true → syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin⌝.
  Proof. rewrite vroot_bframe_x. apply pctx_obgownx_hfat_kind. Qed.
  Lemma vroot_bframe_depth_mono {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ vroot_bframe K n pm x ζm r tπh Xh bkh bs d' g' tid l.
  Proof.
    iIntros (??) "(%tπ & %H1 & %H2 & %H3 & %H4 & F)". iExists tπ. do 4 (iSplit; [done|]).
    by iApply pctx_obgown_depth_mono.
  Qed.

  Lemma vroot_bown_gplug_open {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K} (lt: lty 𝔅)
      r x ζm bs d g tid l :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) → ptr_valid_range l (syn_vbsize x) →
    vroot_bown (pctx_plug K lt) (pctx_rfn K x ζm [] r) bs d g tid l ⊢
    ∃ tπh bkh, ltype_obownb bkh false false (pctx_hfat K true) (pctx_hinv K false) lt (pctx_mode K 1) (lty_pat lt) r tπh
      (pctx_depth K d) g tid (pctx_thin_ptr K (lty_size lt) x l) ∗
    vroot_bframe K (lty_size lt) (prfn_pmeta r) x ζm r tπh (lty_vxexcl lt r) bkh bs d g tid l ∗
    ⌜∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)⌝.
  Proof.
    iIntros (Hlsh Hpm Hv) "(%tπ & %Hpin & %Hpin2 & Own)". rewrite lty_pat_plug.
    have ? : PctxNoRef K by apply pctx_owned_noref.
    have Hw : pctx_swf K by apply pctx_swf_c.
    have Ht : pctx_tpmok K by apply pctx_tpmok_c.
    iDestruct (ltype_bown_len with "Own") as %Hlk; [by rewrite pctx_rfn_vbsize|].
    rewrite pctx_rfn_vbsize // in Hlk.
    have Hbs : length bs = syn_vbsize x by rewrite -(Hlk inhabitant) Hpin prfn_breg_length.
    iDestruct (ltype_obown_gplug_open with "Own") as (tπh bkh) "(H & Fr & %Hlh)"; [done|done|done|].
    iDestruct (pctx_obgownb_in with "Fr") as %Hin.
    iDestruct (pctx_obgownb_umsep with "Fr") as %Hums.
    iExists tπh, bkh. iFrame "H". iSplit; [|done]. iExists tπ. iFrame "Fr". iPureIntro.
    split; [done|]. split; [done|]. split; [|done].
    intros Hreg' π r'' Hr''. destruct (pctx_hfits_valid K x ζm [] l Hreg' Hin Hw Ht Hv) as (Hf & Hb & Hs).
    rewrite -Hpm in Hf Hs. rewrite (prfn_bmask_plug K x ζm [] r r'') //. by rewrite Hlh Hbs Hs.
  Qed.

  Lemma vroot_bframe_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxSwf K} n pm x ζm (r r': prfn 𝔅) tπh tπh'
      Xh bkh bs d g tid l ob :
    prfn_pmeta r = pm → prfn_pmeta r' = pm → hole_cond ob r r' tπh tπh' → hole_ucond K ob r r' tπh tπh' →
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢
    vroot_bframe K n pm (pctx_xset K x ob) ζm r' tπh' Xh bkh (vroot_xbytes K x ob bs) d g tid l.
  Proof.
    iIntros (Hpr Hpr' Hc Hu) "(%tπ & %Hpin & %Hpin2 & %Hmp & %Hpg & Fr)".
    have Hw : pctx_swf K by apply pctx_swf_c.
    have Ht : pctx_tpmok K by apply pctx_tpmok_c.
    iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
    iDestruct (pctx_obgown_mself with "[//] Fr") as %Hmself.
    iDestruct (pctx_obgown_change with "Fr") as (tπ') "(Fr & %Hb & %Hbm)"; [done|done|done|exact Hc|exact Hu|].
    destruct (bpins_hole_cond K x ζm [] pm bs (vroot_xbytes K x ob bs) ob r r' tπh tπh' tπ tπ')
      as (Hp1 & Hp2 & Hp3); [done..|by split|done|].
    iExists tπ'. iFrame "Fr". iPureIntro. rewrite pctx_get_xset. by split_and!.
  Qed.

  Lemma vroot_bown_gplug_close {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K} (lt: lty 𝔅)
      r x ζm tπh bkh bs d g tid l :
    prfn_lshape lt r →
    ltype_obownb bkh false false (pctx_hfat K true) (pctx_hinv K false) lt (pctx_mode K 1) (lty_pat lt) r tπh
      (pctx_depth K d) g tid (pctx_thin_ptr K (lty_size lt) x l) -∗
    vroot_bframe K (lty_size lt) (prfn_pmeta r) x ζm r tπh (lty_vxexcl lt r) bkh bs d g tid l -∗
    vroot_bown (pctx_plug K lt) (pctx_rfn K x ζm [] r) bs d g tid l.
  Proof.
    have ? : PctxNoRef K by apply pctx_owned_noref.
    iIntros (Hlsh) "H (%tπ & %Hpin & %Hpin2 & _ & %Hpg & Fr)". iExists tπ. rewrite lty_pat_plug.
    do 2 (iSplit; [done|]). iApply ltype_obown_gplug_close; [done|done|]. iFrame.
  Qed.

  Lemma vroot_xbytes_none {𝔅 𝔄} (K: pctx 𝔅 𝔄) x bs : vroot_xbytes K x None bs = bs.
  Proof. rewrite /vroot_xbytes. by destruct (pctx_in_region K). Qed.

  Lemma vroot_xbytes_some {𝔅 𝔄} (K: pctx 𝔅 𝔄) x fb bs :
    vroot_xbytes K x (Some fb) bs = if pctx_in_region K then list_inserts (pctx_hole_offset K x) fb bs else bs.
  Proof. done. Qed.

  (** Closing the root box of a place without sums retyped at a new hole of the same layout,
      the new hole at a tree that keeps the bytes ([ob = None]) or writes the bytes [fb]
      ([ob = Some fb]) into the root bytes ([vroot_xbytes]). *)
  Lemma vroot_bown_gplug_close_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K}
      (lt': lty 𝔅') (r: prfn 𝔅) (r': prfn 𝔅') x (y: ~~𝔅') ζm tπh tπh' Xh bkh bs d g tid l ob :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    (∀ l pm, oroot_okm 𝔅 l pm →
      oroot_okm 𝔅' l pm ∧ syn_msize 𝔅' pm = syn_msize 𝔅 pm ∧ syn_sized 𝔅' = syn_sized 𝔅 ∧
        syn_malign 𝔅' pm = syn_malign 𝔅 pm) →
    prfn_lshape lt' r' → prfn_pmeta r' = prfn_pmeta r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    prfn_pmeta r' = syn_pmeta y → oroot_ok l x →
    (∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)) →
    hole_rcond ob r r' tπh tπh' →
    ltype_obownb bkh false false (pctx_hfat K true) (pctx_hinv K false) lt' (pctx_mode K 1) (lty_pat lt') r' tπh'
      (pctx_depth K d) g tid (pctx_thin_ptr K (lty_size lt') x l) -∗
    vroot_bframe K (lty_size lt') (prfn_pmeta r) x ζm r tπh Xh bkh bs d g tid l -∗
    vroot_bown (pctx_plug (pctx_retype K 𝔅') lt')
      (pctx_rfn (pctx_retype K 𝔅') (pctx_xset (pctx_retype K 𝔅') (pctx_reset K x y) ob) ζm [] r')
      (vroot_xbytes K x ob bs) d g tid l.
  Proof.
    iIntros (Hn Hs Hk Hok' Hlsh Hpm Hpg Hpy Hv Hhl Hc) "H (%tπ & %Hpin & %Hpin2 & %Hmp & _ & Fr)".
    have ? : PctxSwf (pctx_retype K 𝔅') := pctx_swf_c_retype K 𝔅' Hn.
    have Hw : pctx_swf K by apply pctx_swf_c.
    have Ht : pctx_tpmok K by apply pctx_tpmok_c.
    iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
    iDestruct (pctx_obgown_mself with "[//] Fr") as %Hmself.
    have Hlt : ∀ π, length (bt_bytes (tπ π)) = length bs by intros π; rewrite Hpin prfn_breg_length.
    iDestruct (pctx_obgown_slot with "Fr") as %Hsf; [done|done|done|done|done| |exact Hlt|].
    { rewrite pctx_rpmeta_get //. by apply oroot_ok_m. }
    iDestruct (pctx_obgown_retype_gen K _ _ _ x y _ _ r r' tπh tπh' _ (lty_vxexcl lt' r') _ _ _ _ _ _ (ob:=ob) with "Fr")
      as (tπ') "(Fr & %Hkk & %Hkm)"; [done..|].
    destruct (bpins_retype K x y ζm [] (prfn_pmeta r) bs (vroot_xbytes K x ob bs) ob r r'
      tπh tπh' tπ tπ') as (Hp1 & Hp2 & _); try done.
    all: try (by rewrite /vroot_xbytes).
    all: try (by apply Hkm).
    all: try (by rewrite Hpm).
    iExists tπ'. iSplit; [done|]. iSplit; [done|]. rewrite lty_pat_plug.
    iApply ltype_obown_gplug_close; [done|by rewrite pctx_get_xset pctx_get_reset|].
    have Hloc : pctx_thin_ptr (pctx_retype K 𝔅') (lty_size lt')
        (pctx_xset (pctx_retype K 𝔅') (pctx_reset K x y) ob) l = pctx_thin_ptr K (lty_size lt') x l.
    { destruct ob; [|by apply pctx_thin_ptr_reset]. rewrite /pctx_xset pctx_thin_ptr_bset;
        [by apply pctx_thin_ptr_reset|apply pctx_owned_path|by apply pctx_no_sum_retype]. }
    rewrite pctx_hfat_retype // pctx_hinv_retype // pctx_mode_retype pctx_depth_retype Hloc Hpm. iFrame.
  Qed.
  Lemma vroot_bown_gplug_pmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K} (lt: lty 𝔅)
      x ζm q' bs d g tid l :
    vroot_bown (pctx_plug K lt) (pctx_rfn K x ζm [] (lty_rfn lt (pctx_get K x) ζm q')) bs d g tid l ⊢
    ⌜prfn_pmeta (lty_rfn lt (pctx_get K x) ζm q') = syn_pmeta (pctx_get K x)⌝.
  Proof.
    iIntros "H". iDestruct (vroot_bown_vown with "H") as "H". rewrite lty_pat_plug.
    by iApply (ltype_own_gplug_pmeta with "H").
  Qed.

  Lemma vroot_bown_gplug_open_rfn {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K} (lt: lty 𝔅)
      x ζm q' bs d g tid l :
    ptr_valid_range l (syn_vbsize x) →
    vroot_bown (pctx_plug K lt) (pctx_rfn K x ζm [] (lty_rfn lt (pctx_get K x) ζm q')) bs d g tid l ⊢
    ∃ tπh bkh, ltype_obownb bkh false false (pctx_hfat K true) (pctx_hinv K false) lt (pctx_mode K 1) (lty_pat lt)
      (lty_rfn lt (pctx_get K x) ζm q') tπh (pctx_depth K d) g tid (pctx_thin_ptr K (lty_size lt) x l) ∗
    vroot_bframe K (lty_size lt) (syn_pmeta (pctx_get K x)) x ζm (lty_rfn lt (pctx_get K x) ζm q')
      tπh (lty_vxexcl lt (lty_rfn lt (pctx_get K x) ζm q')) bkh bs d g tid l ∗
    ⌜∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)⌝.
  Proof.
    iIntros (Hv) "Own". iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    rewrite -Hpm. iApply vroot_bown_gplug_open; [apply lty_rfn_lshape|done|done|done].
  Qed.

  (** The evaluation of the place of the hole. *)
  Lemma wp_vroot_bframe_expr {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid (l: thin_ptr)
      (e: expr) (G R: iProp Σ) :
    ↑naN ⊆ E → pctx_mok K false →
    WP e @ E {{ v, ⌜v = #(l)⌝ ∗ R ∗ G }} -∗ vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗
    WP pctx_expr K e @ E {{ v, ⌜v = #(pctx_thin_ptr K n x l)⌝ ∗ R ∗ G ∗
      vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l }}.
  Proof.
    iIntros (HE Hmok) "WP (%tπ & %H1 & %H2 & %H3 & %H4 & Own)". iApply wp_pe_addr.
    iApply (pctx_obgown_pe_wp _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R ∗ G)%I with "[] [WP] Own");
      [done|done|done|done|by iApply bk_wf_nil|..].
    - iApply (wp_wand with "WP"). iIntros (v) "(-> & R & G)". iExists l, PMThin.
      iSplit; [done|]. by iFrame.
    - iIntros (pm') "[R G] Own". iFrame. iPureIntro. by split_and!.
  Qed.

  (** The evaluation of the place of the hole from the pointer to the root (of the metadata of
      its value [x], at [l] with the alignment and the vtables of [vptr_ok]). *)
  Lemma wp_vroot_bframe_gptr {𝔅 𝔄} (b: bool) E (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid (l: thin_ptr)
      (e: expr) (G R: iProp Σ) :
    ↑naN ⊆ E → pctx_mok K true → pm_valid (syn_pmeta x) → ptr_valid_range l (syn_vbsize x) →
    lm_tvalid (syn_meta 𝔄) → vptr_ok l x -∗
    WP e @ E {{ v, ⌜v = MLitV (ptr_value l (syn_pmeta x))⌝ ∗ R ∗ G }} -∗
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l -∗
    WP pe_addr (pctx_place K (PEDeref (syn_kind 𝔄) (if b then None else Some (lm_strategy (syn_meta 𝔄))) (PEVal e))) @ E {{ v, ⌜v = #(pctx_thin_ptr K n x l)⌝ ∗ R ∗ G ∗
      vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l }}.
  Proof.
    iIntros (HE Hmok Hpv Hvb Htv) "#Vp WP (%tπ & %H1 & %H2 & %H3 & %H4 & Own)". iApply wp_pe_addr.
    iApply (pctx_obgown_pe_wp_gen _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true (R ∗ G)%I with "[] [] [WP] Own");
      [done|done|done|done|by iApply bk_wf_nil|by iApply (tail_vfacts_intro with "Vp")|..].
    - cbn [pe_wp]. iApply (wp_wand with "WP"). iIntros (v) "(-> & R & G)". iExists l, (syn_pmeta x).
      iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
      iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; by iApply (vptr_ok_dok with "Vp")|]. iFrame. by iPureIntro.
    - iIntros (pm') "[R G] Own". iFrame. iPureIntro. by split_and!.
  Qed.

  (** The root owned pointer, with the facts at the value [x₀] of the pointee (of the metadata
      of the refinement). *)
  Lemma vroot_own_own_eq {𝔄} n (lt: lty 𝔄) l bs r (x₀: ~~𝔄) D tid v :
    prfn_pmeta r = syn_pmeta x₀ →
    vroot_own (OwnPtrLty n lt) (inr (l, bs, r)) D tid v ⊣⊢
    ∃ d g, ⌜v = MLitV (ptr_value l (syn_pmeta x₀))⌝ ∗ ⌜oroot_ok l x₀⌝ ∗ vptr_ok l x₀ ∗
      ⌜S d ≤ D ∧ g ≤ D⌝ ∗ oroot_fr n x₀ l ∗ vroot_bown lt r bs d g tid l.
  Proof.
    intros Hpm. rewrite /prfn_pmeta in Hpm. rewrite /= /prfn_pmeta Hpm.
    rewrite (oroot_fr_pmeta n x₀ (prfn_wit r)) // (vptr_ok_pmeta l (prfn_wit r) x₀) //.
    by setoid_rewrite (oroot_ok_pmeta l x₀ (prfn_wit r)).
  Qed.

  (** Closing a root owned pointer with the facts of a value [x₀] of the metadata of the new
      refinement. *)
  Lemma vroot_own_own_intro {𝔄} n (lt: lty 𝔄) l bs r (x₀: ~~𝔄) D d g tid :
    prfn_pmeta r = syn_pmeta x₀ → S d ≤ D → g ≤ D →
    ⌜oroot_ok l x₀⌝ -∗ vptr_ok l x₀ -∗ oroot_fr n x₀ l -∗ vroot_bown lt r bs d g tid l -∗
    vroot_own (OwnPtrLty n lt) (inr (l, bs, r)) D tid (MLitV (ptr_value l (syn_pmeta x₀))).
  Proof.
    iIntros (Hpm ??) "% #Vp Fr Own". rewrite vroot_own_own_eq //. iExists d, g. by iFrame "∗#%".
  Qed.

  (** The pointer cells on the path below the root pointer, with the facts of the referent of
      the root pointer (as [pctx_ptrs]). *)
  Definition pctx_vptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → iProp Σ :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → iProp Σ with
    | GPOwn _ _ K' => λ x, ⌜ptr_valid_range x.1.1 (syn_vbsize x.2)⌝ ∗ vptr_ok x.1.1 x.2 ∗
        pctx_ptrs K' n x.2 x.1.1
    | PUniq _ K' => λ x, ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)) ∧
        syn_vsized_of (uniq_bor_current x)⌝ ∗ vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_ptrs K' n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    | PShr _ K' => λ x, ⌜ptr_valid_range x.1 (pctx_size K' n)⌝ ∗ vptr_ok x.1 x.2 ∗
        pctx_ptrs K' n x.2 x.1
    | PResUniq _ K' => λ x, ⌜ptr_valid_range (uniq_bor_thin_ptr x) (pctx_size K' n)⌝ ∗
        vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_ptrs K' n (uniq_bor_current x) (uniq_bor_thin_ptr x)
    | _ => λ _, True
    end%I.

  Lemma pctx_vptrs_uend_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x :
    pctx_uend K = Some κ →
    pctx_vptrs K n x -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x))⌝.
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ]; try done; simpl;
      intros Hu; try (destruct K; [by iIntros "[[% _] _]"|..]);
      iIntros "(_ & _ & P)"; by iApply (pctx_ptrs_uend_valid with "P").
  Qed.

  Lemma pctx_vptrs_uend_vsized {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x :
    pctx_uend K = Some κ → pctx_vptrs K n x -∗ ⌜syn_vsized 𝔅⌝.
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ]; try done; simpl;
      intros Hu; try (destruct K; [by iIntros "[[_ %] _]"|..]);
      iIntros "(_ & _ & P)"; by iApply (pctx_ptrs_uend_vsized with "P").
  Qed.

  (** The location of the hole is valid. *)
  Lemma pctx_vptrs_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} x :
    syn_sized 𝔅 →
    pctx_vptrs K (syn_bsize 𝔅) x -∗ ⌜ptr_valid_range (pctx_vloc K (syn_bsize 𝔅) x) (syn_bsize 𝔅)⌝.
  Proof.
    rename select (PctxVRoot K) into HR. intros Hsz.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ]; try done; simpl;
      iIntros "(%Hv & _ & P)";
      [iDestruct (pctx_ptrs_valid_gen with "P") as %HP|iDestruct (pctx_ptrs_valid_gen with "P") as %HP|
       iDestruct (pctx_ptrs_valid with "P") as %HP|iDestruct (pctx_ptrs_valid with "P") as %HP];
      iPureIntro; try (match type of Hv with _ ∧ _ => destruct Hv as [Hv _] end);
      auto.
  Qed.

  (** The hole of a place below no shared reference is aligned to the static alignment of its
      type ([pctx_ptrs_aligned], from the referent of the root pointer). *)
  Lemma pctx_vptrs_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoShr K} n x :
    pctx_sized K →
    pctx_vptrs K n x -∗ ⌜thin_ptr_aligned (pctx_vloc K n x) (syn_align 𝔅)⌝.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HN.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ];
      try done; simpl in *; intros HS.
    - iIntros "(%Hv & #Vp & P)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (pctx_ptrs_aligned with "P") as %H; [done|]. iPureIntro. by apply H.
    - iIntros "([%Hv _] & #Vp & P)". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      iDestruct (pctx_ptrs_aligned with "P") as %H; [done|]. iPureIntro. by apply H.
  Qed.

  Lemma pctx_vroot_dlev {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} : 1 ≤ pctx_dlev K.
  Proof. rename select (PctxVRoot K) into HR. destruct K; try done; simpl; lia. Qed.


  (** The later credits for an access to the hole below a root pointer, at a depth [D]: those
      of [pctx_acc] below the root pointer (one per pointer on the path, at most [D]). *)
  Definition pctx_vacc_cred {𝔅 𝔄} (K: pctx 𝔅 𝔄) (D: nat) : nat :=
    match pctx_ulfts K with [] => 0 | _ => D end.

  Lemma pctx_vacc_cred_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) D : pctx_vacc_cred K D ≤ D.
  Proof. rewrite /pctx_vacc_cred. destruct (pctx_ulfts K); lia. Qed.

  (** ** The accesses at byte trees *)

  (** The pointer cells below the root pointer at their bytes (as [pctx_bptrs]), with the facts
      of the referent of the root pointer (as [pctx_vptrs]). *)
  Definition pctx_vbptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) : ~~𝔄 → list (bkend * list abyte) → iProp Σ :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → list (bkend * list abyte) → iProp Σ with
    | GPOwn _ _ K' => λ x bss, ⌜ptr_valid_range x.1.1 (syn_vbsize x.2) ∧ pm_valid (syn_pmeta x.2)⌝ ∗
        vptr_ok x.1.1 x.2 ∗ pctx_bptrs K' n x.2 x.1.1 bss
    | PUniq _ K' => λ x bss, ⌜ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)) ∧
        syn_vsized_of (uniq_bor_current x) ∧ pm_valid (syn_pmeta (uniq_bor_current x))⌝ ∗
        vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_bptrs K' n (uniq_bor_current x) (uniq_bor_thin_ptr x) bss
    | PShr _ K' => λ x bss, ⌜ptr_valid_range x.1 (pctx_size K' n)⌝ ∗ vptr_ok x.1 x.2 ∗
        pctx_bptrs K' n x.2 x.1 bss
    | PResUniq _ K' => λ x bss, ⌜ptr_valid_range (uniq_bor_thin_ptr x) (pctx_size K' n)⌝ ∗
        vptr_ok (uniq_bor_thin_ptr x) (uniq_bor_current x) ∗
        pctx_bptrs K' n (uniq_bor_current x) (uniq_bor_thin_ptr x) bss
    | _ => λ _ _, True
    end%I.

  Lemma pctx_vbptrs_vptrs {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x bss : pctx_vbptrs K n x bss ⊢ pctx_vptrs K n x.
  Proof.
    destruct K; simpl; try by iIntros.
    all: iIntros "(%H & $ & P)"; iSplit; [iPureIntro; clear -H; naive_solver|by iApply pctx_bptrs_ptrs].
  Qed.

  Lemma pctx_vbptrs_pe_wp {𝔅 𝔄} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} n (G: iProp Σ) x bss
      (e: expr) (R: iProp Σ) (b: bool) :
    ↑naN ⊆ E → (b → pctx_ptail K false) → pctx_mok K false →
    WP e @ E {{ v, ⌜v = MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))⌝ ∗ R ∗ G }} -∗
    pctx_vbptrs K n x bss -∗
    pe_wp b E (pctx_place K (PEVal e)) (λ l pm, ⌜l = pctx_vloc K n x ∧
      (b → pm = syn_pmeta (pctx_get K x))⌝ ∗ R ∗ G ∗ pctx_vbptrs K n x bss).
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ]; try done;
      try pctx_owned_contra; cbn [pctx_place pctx_vbptrs pctx_vrloc pctx_vrmeta pctx_ptail pctx_mokb];
      intros HE Hb Hmok; rewrite /pctx_vloc /=.
    - iIntros "WP (%Hv & #Vp & P)".
      iApply (pctx_bptrs_pe_wp _ K n x.2 x.1.1 bss _ b true (R ∗ G)%I with "[WP] P");
        [done|done|done|done|..].
      + iApply (wp_wand with "WP"). iIntros (v) "(-> & R & G)". iExists x.1.1, (syn_pmeta x.2).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        (iSplitR; [iApply (vptr_ok_dok with "Vp"); by eapply syn_vbsize_tvalid, (proj1 Hv)|]) || (iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); by eapply syn_vbsize_tvalid, (proj1 Hv)|]).
        iSplit; [iPureIntro; split; [done|intros _; split; [done|intros _; clear -Hv; naive_solver]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); exact (proj1 Hv)|]. iFrame.
      + iIntros (pm Hpm) "[R G] P". by iFrame "∗#%".
    - iIntros "WP (%Hv & #Vp & P)".
      iApply (pctx_bptrs_pe_wp _ K n (uniq_bor_current x) (uniq_bor_thin_ptr x) bss _ b true (R ∗ G)%I
        with "[WP] P"); [done|done|done|done|..].
      + iApply (wp_wand with "WP"). iIntros (v) "(-> & R & G)".
        iExists (uniq_bor_thin_ptr x), (syn_pmeta (uniq_bor_current x)).
        iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
        (iSplitR; [iApply (vptr_ok_dok with "Vp"); by eapply syn_vbsize_tvalid, (proj1 Hv)|]) || (iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); by eapply syn_vbsize_tvalid, (proj1 Hv)|]).
        iSplit; [iPureIntro; split; [done|intros _; split; [done|intros _; clear -Hv; naive_solver]]|].
        iSplitR; [iApply (tail_vfacts_intro with "Vp"); exact (proj1 Hv)|]. iFrame.
      + iIntros (pm Hpm) "[R G] P". by iFrame "∗#%".
  Qed.

  (** The address of the hole, with the pointer cells at their bytes. *)
  Lemma wp_pctx_vbptrs {𝔅 𝔄} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} n (G: iProp Σ) x bss
      (e: expr) (R: iProp Σ) :
    ↑naN ⊆ E → pctx_mok K false →
    WP e @ E {{ v, ⌜v = MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))⌝ ∗ R ∗ G }} -∗
    pctx_vbptrs K n x bss -∗
    WP pctx_vexpr K e @ E {{ v, ⌜v = #(pctx_vloc K n x)⌝ ∗ R ∗ G ∗ pctx_vbptrs K n x bss }}.
  Proof.
    iIntros (HE Hmok) "WP P". iApply wp_pe_addr.
    iApply (pe_wp_mono with "[] [WP P]"); [|by iApply (pctx_vbptrs_pe_wp _ K n G x bss e R false with "WP P")].
    iIntros (l pm) "([-> _] & $ & $ & $)". done.
  Qed.

  (** The pointer to a sized hole ([b]) or its address, with the pointer cells at their
      bytes. *)
  Lemma wp_pctx_vbptrs_prog {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} n
      (G: iProp Σ) x bss (e: expr) (R: iProp Σ) (t b: bool) :
    ↑naN ⊆ E → pctx_mok K false →
    WP e @ E {{ v, ⌜v = MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))⌝ ∗ R ∗ G }} -∗
    pctx_vbptrs K n x bss -∗
    WP pe_eval t b (pctx_place K (PEVal e)) @ E
      {{ v, ⌜v = pe_tres t false (pctx_vloc K n x) PMThin⌝ ∗ R ∗ G ∗ pctx_vbptrs K n x bss }}.
  Proof.
    iIntros (HE Hmok) "WP P". iApply (wp_pe_eval_thin t b); [by apply pctx_place_prog_sized|].
    iApply (pe_wp_mono with "[] [WP P]"); [|by iApply (pctx_vbptrs_pe_wp _ K n G x bss e R false with "WP P")].
    iIntros (l pm) "([-> _] & $ & $ & $)". done.
  Qed.

  Lemma wp_pctx_vbb {𝔅 𝔄} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} n (G: iProp Σ) x bss
      (e: expr) (R: iProp Σ) (t b: bool) :
    ↑naN ⊆ E → (b → pctx_ptail K false) → pctx_mok K false →
    WP e @ E {{ v, ⌜v = MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))⌝ ∗ R ∗ G }} -∗
    pctx_vbptrs K n x bss -∗
    WP pe_eval t b (pctx_place K (PEVal e)) @ E {{ v,
      ⌜v = pe_tres t b (pctx_vloc K n x) (syn_pmeta (pctx_get K x))⌝ ∗ R ∗ G ∗ pctx_vbptrs K n x bss }}.
  Proof.
    iIntros (HE Ht Hmok) "WP P". iApply wp_pe_eval.
    iApply (pe_wp_mono with "[] [WP P]"); [|by iApply (pctx_vbptrs_pe_wp _ K n G x bss e R b with "WP P")].
    iIntros (l pm) "([-> %Hpm] & $ & $ & $)". iPureIntro. destruct b; [by rewrite Hpm|done].
  Qed.

  Lemma pctx_vbptrs_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} x bss :
    syn_sized 𝔅 →
    pctx_vbptrs K (syn_bsize 𝔅) x bss -∗ ⌜ptr_valid_range (pctx_vloc K (syn_bsize 𝔅) x) (syn_bsize 𝔅)⌝.
  Proof. iIntros (?) "P". iApply pctx_vptrs_valid; [done|]. by iApply pctx_vbptrs_vptrs. Qed.

  Lemma pctx_vbptrs_uend_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x bss :
    pctx_uend K = Some κ →
    pctx_vbptrs K n x bss -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x))⌝.
  Proof. iIntros (?) "P". iApply pctx_vptrs_uend_valid; [done|]. by iApply pctx_vbptrs_vptrs. Qed.

  Lemma pctx_vbptrs_uend_vsized {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x bss :
    pctx_uend K = Some κ → pctx_vbptrs K n x bss -∗ ⌜syn_vsized 𝔅⌝.
  Proof. iIntros (?) "P". iApply pctx_vptrs_uend_vsized; [done|]. by iApply pctx_vbptrs_vptrs. Qed.

  (** The closer of an access to the hole below a root pointer, at byte trees (as
      [pctx_gcloser]): the root at a new depth [D'] (with a receipt for it), at the value
      [pctx_xset K x ob]. The hole is at its fat position ([pctx_vfat]); [xb] is the mode of the
      access. *)
  Definition pctx_vbcloser_gen (xb vf: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (r: prfn 𝔅) (x: ~~𝔄)
      (ζm: blk_map) (tπh: proph btree) (bkh: bkend) (bss: list (bkend * list abyte)) (D: nat) (tid: thread_id)
      (v: val) (E: coPset) (G G': iProp Σ) : iProp Σ :=
    ∀ (lt': lty 𝔅) r' dh' gh' D' ζl' (qq: Qp) (R: iProp Σ) ob tπh',
      ⌜lty_hok K lt'⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗ ⌜lty_size lt' = lty_size lt⌝ -∗
      ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' (ζl ++ ζl')⌝ -∗ ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜lty_rok lt' (lty_pat lt') r'⌝ -∗
      ⌜prfn_lshape lt' r'⌝ -∗ ⌜D ≤ D' ∧ dh' + pctx_dlev K ≤ D' ∧ gh' ≤ D'⌝ -∗
      ⌜hole_ok K (pctx_kind K (Owned 0) x) ob r r' tπh tπh'⌝ -∗ ⌜hole_xcond xb K lt r lt' r' (lty_pat lt')⌝ -∗
      ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
      (⌜pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧
          pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)⌝ ∨
        pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt')) -∗
      ⧖D' -∗ G' -∗ pctx_vbptrs K (lty_size lt) x bss -∗ qq:+[ζl'] -∗
      (qq:+[ζl'] ={E}=∗ hole_bown bkh false vf (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt') r'
          tπh' dh' gh' tid (pctx_vloc K (lty_size lt) x) ∗ R) ={E}=∗
      vroot_own (pctx_plug K lt') (pctx_vrfn K (pctx_xset K x ob) ζm r') D' tid v ∗ G ∗ R.

  Definition pctx_vbcloser (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) := pctx_vbcloser_gen xb (pctx_vfat K) K.

  Definition pctx_vbacc_res_gen (xb vf: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (r: prfn 𝔅) (x: ~~𝔄)
      (ζm: blk_map) (D: nat) (tid: thread_id) (v: val) (E: coPset) (G: iProp Σ) : iProp Σ :=
    ∃ (G': iProp Σ) dh gh tπh bkh bss, ⌜Timeless G'⌝ ∗ G' ∗ (G' &&{↑NllftG}&&> G) ∗
      ⌜v = MLitV (ptr_value (pctx_vrloc K (lty_size lt) x) (pctx_vrmeta K x))⌝ ∗
      ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D ∧ pctx_in K x⌝ ∗ ⌜hole_agree K x r tπh⌝ ∗ hole_bk xb vf bkh ∗
      hole_bown bkh false vf (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt) r tπh dh gh tid
        (pctx_vloc K (lty_size lt) x) ∗
      pctx_vbptrs K (lty_size lt) x bss ∗ pctx_uincl K lt ∗
      pctx_vbcloser_gen xb vf K lt r x ζm tπh bkh bss D tid v E G G'.
  Definition pctx_vbacc_res (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) := pctx_vbacc_res_gen xb (pctx_vfat K) K.

  (** For a sized hole the flag of a fat position does not matter. *)
  Lemma hole_bown_sized {iv: bool} {𝔅} `{!Sized 𝔅} o v (lt: lty 𝔅) k p r tπh d g tid l :
    hole_bown [] o v iv lt k p r tπh d g tid l ⊣⊢ hole_bown [] o false iv lt k p r tπh d g tid l.
  Proof. destruct k; simpl; [apply ltype_obown_sized|apply ltype_own_gcp_sized]. Qed.

  Lemma pctx_vbacc_res_sized {𝔅 𝔄} `{!Sized 𝔅} xb vf (K: pctx 𝔅 𝔄) lt r x ζm D tid v E G :
    pctx_vbacc_res_gen xb vf K lt r x ζm D tid v E G -∗ pctx_vbacc_res_gen xb false K lt r x ζm D tid v E G.
  Proof.
    iIntros "(%G' & %dh & %gh & %tπh & %bkh & %bss & % & G' & GG & % & % & % & (%Hvf & %Hxb & #Wf) & H & P & #UI & Cl)".
    destruct vf; last first.
    { iExists G', dh, gh, tπh, bkh, bss. by iFrame "∗#%". }
    have -> : bkh = [] by apply Hvf.
    iExists G', dh, gh, tπh, [], bss. iSplit; [done|]. iFrame "G' GG". iSplit; [done|]. iSplit; [done|].
    iSplit; [done|]. iSplit; [iSplit; [done|by iSplit]|].
    rewrite hole_bown_sized. iFrame "H P UI".
    iIntros (lt' r' dh' gh' D' ζl' qq R ob tπh' ??????????) "#Hsm Oks ⧖ G' P toks VS".
    iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] [//] [//] [//] Hsm Oks ⧖ G' P toks [VS]").
    iIntros "toks". iMod ("VS" with "toks") as "[H $]". by rewrite hole_bown_sized.
  Qed.

  Lemma xset_own_fst {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') (x: ~~(boxₛ 𝔄')) ob :
    (pctx_xset (GPOwn bo n K) x ob).1.1 = x.1.1 ∧ (pctx_xset (GPOwn bo n K) x ob).2 = pctx_xset K x.2 ob.
  Proof. by destruct ob. Qed.

  Lemma vroot_bacc_own (xb: bool) {𝔅 𝔄'} bo n (K: pctx 𝔅 𝔄') `{!PctxNoShr K} `{!PctxSwf K} (lt: lty 𝔅) r x ζm D tid v E G :
    hole_xhook xb → pctx_uok K lt → lazyE ⊆ E → Timeless G →
    prfn_pmeta r = syn_pmeta (pctx_get K x.2) → prfn_lshape lt r → hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft (GPOwn bo n K) false]) -∗ G -∗
    £(pctx_vacc_cred (GPOwn bo n K) D) -∗
    vroot_own (pctx_plug (GPOwn bo n K) lt) (pctx_vrfn (GPOwn bo n K) x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb (GPOwn bo n K) lt r x ζm D tid v E G.
  Proof.
    iIntros (Hk Hu ?? Hpm Hlsh Hxp) "#LFT #PROPH #UNIQ #Gk G £ /=". iDestruct 1 as (d g -> Hvr) "(#Vp & %Hle & Fr0 & Own)".
    have Hw : pctx_swf K by apply pctx_swf_c.
    have Ht : pctx_tpmok K by apply pctx_tpmok_c.
    have Hpm0 := pctx_rfn_pmeta_get K x.2 ζm [] r Hw Ht Hpm.
    have Hv : ptr_valid_range x.1.1 (syn_vbsize x.2).
    { destruct Hvr as [Hv _]. by rewrite -(syn_vbsize_pmeta (prfn_wit (pctx_rfn K x.2 ζm [] r))). }
    destruct x as [[l' bs] y]. cbn [fst snd] in *.
    iAssert (vptr_ok l' y) as "#Vpy"; [by iApply (vptr_ok_pmeta_wand _ _ _ Hpm0 with "Vp")|].
    iDestruct "Own" as (tπ Hpin Hpin2) "Own". iEval (rewrite lty_pat_plug) in "Own".
    (* The new box value: its bytes are written in the region of the root. *)
    have Ex3 : ∀ ob, (pctx_xset (GPOwn bo n K) (l', bs, y) ob).1.2 = if pctx_in_region K then
        (match ob with Some fb => list_inserts (pctx_hole_offset K y) fb bs | None => bs end) else bs.
    { intros ob. destruct ob; simpl; [by rewrite Nat.add_0_r|by destruct (pctx_in_region K)]. }
    have Hpm1 : ∀ ob r', prfn_pmeta r' = prfn_pmeta r →
        syn_pmeta (prfn_wit (pctx_rfn K (pctx_xset K y ob) ζm [] r')) =
        syn_pmeta (prfn_wit (pctx_rfn K y ζm [] r)).
    { intros ob r' Hpm'.
      change (prfn_pmeta (pctx_rfn K (pctx_xset K y ob) ζm [] r') = prfn_pmeta (pctx_rfn K y ζm [] r)).
      by rewrite !pctx_rfn_rpmeta // xset_rpmeta Hpm'. }
    destruct (pctx_in_region K) eqn:Hreg.
    - (* The hole is in the region of the root box: through the frame of [K]. *)
      have HKn : PctxNoRef K by apply pctx_in_region_noref; rewrite Hreg.
      iDestruct (ltype_bown_len with "Own") as %Hlk; [by rewrite pctx_rfn_vbsize|].
      rewrite pctx_rfn_vbsize // in Hlk.
      have Hbs : length bs = syn_vbsize y by rewrite -(Hlk inhabitant) Hpin prfn_breg_length.
      iDestruct (ltype_obown_gplug_open with "Own") as (tπh bkh) "(H & Fr & %Hlh)"; [done|done|done|].
      iDestruct (pctx_obgownb_in with "Fr") as %Hin.
      iDestruct (pctx_obgown_bptrs _ _ _ (lty_size lt) with "Fr") as %Hptrs.
      iDestruct (pctx_obgown_self with "[//] Fr") as %Hself.
      iDestruct (pctx_obgown_mself with "[//] Fr") as %Hmself.
      iDestruct (pctx_obgown_hole_agree with "Fr") as %Hag; [by rewrite Hreg|done|done|].
      iDestruct (pctx_obgownb_umsep with "Fr") as %Hums.
      iDestruct (pctx_obgownb_bkwf with "Fr") as "#Wf".
      iDestruct (pctx_obgownb_hfat with "Fr") as %Hfk.
      have Hmp : pctx_mplug K y ζm [] r (prfn_pmeta r) (length bs) tπh.
      { intros Hreg' π r'' Hr''. destruct (pctx_hfits_valid K y ζm [] l' Hreg' Hin Hw Ht Hv)
          as (Hf & Hb & Hs).
        rewrite -Hpm in Hf Hs. rewrite (prfn_bmask_plug K y ζm [] r r'') //.
        by rewrite Hlh Hbs Hs. }
      iEval (rewrite pctx_in_region_depth; [|by rewrite Hreg]) in "H".
      iMod (Hk with "Fr H") as (Xh bkh' [Hxb Hbk']) "(Fr & H & Xcl)"; [done|by rewrite Hreg|done..|].
      iModIntro. iExists G, d, g, tπh, bkh', []. iSplitR; [done|]. iFrame "G". iSplitR; [iApply guards_refl|].
      iSplitR; [iPureIntro; by rewrite Hpm0|].
      rewrite /pctx_vbcloser_gen.
      cbn [pctx_dlev pctx_kind pctx_vfat pctx_vloc pctx_vbptrs kind_laters fst snd].
      rewrite pctx_in_region_dlev; [|by rewrite Hreg]. rewrite pctx_in_region_kind; [|by rewrite Hreg].
      iSplitR; [iPureIntro; split_and!; [lia|lia|done]|].
      iSplitR; [iPureIntro; by apply (hole_agree_own_reg bo n K l' bs y ζm [] r tπh tπ)|].
      iSplitR.
      { iSplit; [iPureIntro; intros Hf; destruct Hbk' as [->| ->]; [done|by destruct (Hfk Hf) as [?|[? _]]]|].
        iSplit; [iPureIntro; exact Hxb|]. destruct Hbk' as [->| ->]; [done|by iApply "Wf"]. }
      rewrite /pctx_vloc /=. iFrame "H". iSplitR.
      { iSplit; [|iSplit; [done|by iApply Hptrs; rewrite Hreg]]. iPureIntro. split; [done|].
        rewrite -Hpm0. by eapply oroot_ok_pm_valid. }
      iSplitR; [iApply pctx_uincl_none; cbn [pctx_uend]; apply pctx_in_region_uend; by rewrite Hreg|].
      iIntros (lt' r' dh' gh' D' ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ?) [Hc Hcu] Hx)
        "#Hsm Oks #⧖ G [_ P] toks VS".
      iMod ("VS" with "toks") as "[H $]". iFrame "G".
      iMod ("Xcl" $! lt' (lty_pat lt') r' tπh' dh' gh' with "[//] [//] [//] Fr [H]") as (Xh') "(%HX & Fr & H)";
        [iExact "H"|].
      iDestruct (pctx_gclose_frame K [] false true lt lt' 1 (lty_pat lt') r r' y ζm [] tπh tπh' Xh' bkh tπ
        d g dh' gh' (pred D') D' tid l' ob with "Fr [H]") as (tπ'') "[%Hrb Own]";
        [done|done|done|done|done|done|done|simpl in *; lia|simpl in *; lia| |simpl in *; lia|..].
      { rewrite pctx_in_region_depth; [|by rewrite Hreg]. simpl in *. lia. }
      { iExact "H". }
      destruct (bpins_hole_cond K y ζm [] (prfn_pmeta r) bs
        ((pctx_xset (GPOwn bo n K) (l', bs, y) ob).1.2) ob r r' tπh tπh' tπ tπ'')
        as (Hp1 & Hp2 & _); [done|done|done|done|done|done|done|done|done|done|done|by rewrite Ex3 Hreg|].
      iModIntro. destruct (xset_own_fst bo n K (l', bs, y) ob) as [E1 E2].
      have Hq1 := Hpm1 ob r' Hpm'.
      cbn [pctx_plug pctx_vrfn vroot_own]. rewrite E1 E2. iExists (pred D'), D'. iSplit.
      { iPureIntro. change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r) in Hq1. by rewrite Hq1 Hpm0. }
      iSplit; [iPureIntro; by eapply oroot_ok_pmeta|].
      iSplit; [by iApply (vptr_ok_pmeta_wand _ _ _ (eq_sym Hq1) with "Vp")|].
      iSplit; [iPureIntro; simpl in *; lia|].
      rewrite (oroot_fr_pmeta n (prfn_wit (pctx_rfn K y ζm [] r))) //.
      iFrame "Fr0". rewrite /vroot_bown. iExists tπ''. rewrite lty_pat_plug. iFrame "Own". iPureIntro. split; [|done].
      intros π. by rewrite (Hp1 π) -E2.
    - (* Below a pointer in the region of the root box: its bytes are kept. *)
      iDestruct (lc_weaken (pctx_acc_cred K 1 d) with "£") as "£";
        [rewrite /pctx_acc_cred /pctx_vacc_cred /=; destruct (pctx_ulfts K); nia|].
      iMod (pctx_gacc_m xb K lt false true 1 with "LFT PROPH UNIQ Gk G £ Own")
        as (G' dh gh tπh bkh bss) "(% & G' & #G'G & %Hdh & %Hag & #Wf & H & P & #UI & Cl)";
        [done|done|done|done|by rewrite Hreg|done|done|].
      destruct Hdh as (Hdh & Hgh & Hin).
      iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|]. iSplitR; [done|].
      iSplitR; [iPureIntro; by rewrite Hpm0|].
      iSplitR; [iPureIntro; simpl; split_and!; [lia|lia|done]|].
      iSplitR; [iPureIntro; by apply hole_agree_own_noreg|]. iSplitR; [iExact "Wf"|].
      rewrite /pctx_vloc /=. iFrame "H P Vpy". iSplit.
      { iPureIntro. split; [done|].
        rewrite -Hpm0. by eapply oroot_ok_pm_valid. }
      iSplitR; [iExact "UI"|].
      iIntros (lt' r' dh' gh' D' ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ?) Hc Hx)
        "#Hsm Oks #⧖ G' (_ & _ & P) toks VS".
      iMod ("Cl" $! lt' (lty_pat lt') r' dh' gh' (pred D') D' ζl' qq R ob tπh'
        with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks [] G' P toks VS") as (tπ') "(%Hb & Own & $ & $)";
        [simpl in *; lia|..].
      { iApply (persistent_time_receipt_mono with "⧖"). simpl in *. lia. }
      rewrite (pctx_rbytes_noreg _ _ _ _ _ Hreg) in Hb. destruct Hb as [Hb Hbm].
      destruct (xset_own_fst bo n K (l', bs, y) ob) as [E1 E2].
      have Hq1 := Hpm1 ob r' Hpm'.
      iModIntro. cbn [pctx_plug pctx_vrfn vroot_own]. rewrite E1 E2. iExists (pred D'), D'. iSplit.
      { iPureIntro. change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r) in Hq1. by rewrite Hq1 Hpm0. }
      iSplit; [iPureIntro; by eapply oroot_ok_pmeta|].
      iSplit; [by iApply (vptr_ok_pmeta_wand _ _ _ (eq_sym Hq1) with "Vp")|].
      iSplit; [iPureIntro; simpl in *; lia|].
      rewrite (oroot_fr_pmeta n (prfn_wit (pctx_rfn K y ζm [] r))) //.
      iFrame "Fr0". rewrite /vroot_bown. iExists tπ'. rewrite lty_pat_plug Ex3. iFrame "Own". iPureIntro. split.
      + intros π. rewrite Hb Hpin /prfn_breg xset_masks // (prfn_bmask_noreg K y ζm [] r r') //.
      + intros π. rewrite Hbm. apply Hpin2.
  Qed.

  (** The hole is the whole referent of the root unique borrow. *)
  Lemma vroot_bacc_uniq_hole (xb: bool) {𝔅} κ (lt: lty 𝔅) r x ζm D tid v E G :
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (uniq_bor_current x) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft (PUniq κ (PHole (𝔅:=𝔅))) false]) -∗ G -∗
    £(pctx_vacc_cred (PUniq κ (PHole (𝔅:=𝔅))) D) -∗
    vroot_own (pctx_plug (PUniq κ (PHole (𝔅:=𝔅))) lt) (pctx_vrfn (PUniq κ (PHole (𝔅:=𝔅))) x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb (PUniq κ (PHole (𝔅:=𝔅))) lt r x ζm D tid v E G.
  Proof.
    iIntros (?? Hpm) "_ _ _ #Gk G _ /=".
    iDestruct 1 as (d g Hle) "(-> & %Hvr & #Vp & ⧗ & #TIME & #Oi & #Incl & %d' & %g' & %Hle' & C)".
    iModIntro. iExists G, d', g', (λ _, bt_leaf []), [], []. iSplitR; [done|]. iSplitL "G"; [done|].
    iSplitR; [iApply guards_refl|]. iSplitR; [iPureIntro; by rewrite Hpm|].
    iSplitR; [iPureIntro; simpl in *; split_and!; [lia|lia|done]|].
    iSplitR; [iPureIntro; apply hole_agree_uniq, hole_agree_hole|]. iSplitR; [iSplit; [done|by iSplit]|].
    rewrite /pctx_vloc /=. iSplitL "C"; [done|]. iSplitR.
    { iSplit; [|iSplit; [|done]].
      - iPureIntro.
        split; [|split; [exact (ty_vvalid_vsized _ _ _ Hvr)|rewrite -Hpm; exact (ty_vvalid_pm_valid _ _ _ Hvr)]].
        apply (ty_vvalid_vbsize (lty_fold lt)).
        erewrite ty_vvalid_pmeta; [exact Hvr|]. by rewrite -Hpm.
      - by iApply (vptr_ok_pmeta_wand with "Vp"). }
    iSplitR; [iExact "Incl"|].
    iIntros (lt' r' dh' gh' D' ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ?) _ _) "_ Oks _ G _ toks VS".
    iAssert (oincl κ (lty_pat lt'))%I as "#Oi'".
    { iDestruct "Oks" as "[[_ %Ho]|Mix]";
        [by iApply (oincl_sub with "Oi")|by iApply (oincl_mix with "Oi Mix")]. }
    iMod ("VS" with "toks") as "[C $]". iFrame "G". iModIntro.
    have Ex : pctx_xset (PUniq κ PHole) x ob = x.
    { destruct ob; [apply uniq_bor_set_current_id|done]. }
    rewrite Ex. iExists D', D'. iSplit; [done|]. rewrite /= Hf Hpm'. iSplit; [done|]. iFrame "⧗ TIME Oi' Incl".
    iSplit; [iPureIntro; erewrite ty_vvalid_pmeta; [exact Hvr|]; by rewrite /prfn_pmeta in Hpm'|].
    iSplit; [iApply (vptr_ok_pmeta_wand with "Vp"); by rewrite /prfn_pmeta in Hpm'|].
    iExists dh', gh'. iFrame "C".
    iPureIntro. simpl in *. lia.
  Qed.

  (** The hole is below the root unique borrow, whose referent is compound: as
      [pctx_acc_uniq_cpd] ([pctx_acc_ubody] at [o = false]; the node holds [oincl], its
      referent in [Uniq] mode the outer tokens, [lty_vown]). *)
  Lemma vroot_bacc_uniq_cpd (xb: bool) {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') `{!PctxNoShr K} `{!PctxSwf K} (lt: lty 𝔅) r x ζm D tid v E G :
    hole_xhook xb → pctx_uok K lt → pctx_nonempty K → lty_uok URoot (pctx_plug K lt) → lazyE ⊆ E →
    Timeless G → prfn_pmeta r = syn_pmeta (pctx_get (PUniq κ K) x) → prfn_lshape lt r → hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft (PUniq κ K) false]) -∗ G -∗
    £(pctx_vacc_cred (PUniq κ K) D) -∗
    vroot_own (pctx_plug (PUniq κ K) lt) (pctx_vrfn (PUniq κ K) x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb (PUniq κ K) lt r x ζm D tid v E G.
  Proof.
    rename select (PctxNoShr K) into HKs0. rename select (PctxSwf K) into HKw0.
    iIntros (Hk Hu HK HKs HE ? Hpm0 Hlsh Hxp) "#LFT #PROPH #UNIQ #Gk G £ /=".
    iDestruct 1 as (d g Hle) "(-> & %Hvr & #Vp & ⧗ & #TIME & #Oi & #Incl & %d' & %g' & %Hle' & C)".
    have Hw : pctx_swf K by apply pctx_swf_c.
    have Ht : pctx_tpmok K by apply pctx_tpmok_c.
    have Hpm : ∀ ob r1, prfn_pmeta r1 = prfn_pmeta r →
      prfn_pmeta (pctx_rfn K (pctx_xset K (uniq_bor_current x) ob) ζm [] r1) = syn_pmeta (uniq_bor_current x).
    { intros ob r1 Hr1. rewrite pctx_rfn_rpmeta // xset_rpmeta Hr1 -(pctx_rfn_rpmeta K (uniq_bor_current x) ζm [] r) //.
      by apply pctx_rfn_pmeta_get. }
    have Hpm1 := Hpm None r eq_refl. cbn [pctx_xset] in Hpm1.
    have Hvx : ptr_valid_range (uniq_bor_thin_ptr x) (syn_vbsize (uniq_bor_current x)).
    { apply (ty_vvalid_vbsize (lty_fold (pctx_plug K lt))).
      erewrite ty_vvalid_pmeta; [exact Hvr|]. by rewrite -Hpm1. }
    iDestruct (lc_weaken (1 + pctx_acc_cred K 0 d') with "£") as "£";
      [have := pctx_acc_cred_le K 0 d'; rewrite /pctx_vacc_cred /=; nia|].
    rewrite /ltype_own lty_pat_plug.
    iMod (pctx_acc_ubody xb false κ (uniq_bor_ξi x) K lt (lty_pat lt) r (uniq_bor_current x) ζm [] d' g'
      tid (uniq_bor_thin_ptr x) E G with "LFT PROPH UNIQ Gk G £ Oi Incl C")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & %Hdh & %Hag & #Wf & H & P & #UI & Cl)";
      [apply pctx_no_shr_holds|done|exact HKs|apply (pctx_gacc_gen xb K lt Hk); [apply pctx_no_shr_holds|exact HKw0|exact Hu]
        |done|exact Hpm0|exact Hvx|exact Hlsh|exact Hxp|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iSplitR; [done|]. iSplitL "G'"; [done|].
    iSplitR; [done|]. iSplitR; [iPureIntro; by rewrite Hpm1|].
    iSplitR; [iPureIntro; simpl in *; split_and!; [lia|lia|done]|].
    iSplitR; [iPureIntro; by apply hole_agree_uniq|].
    have Hb : pctx_holeb K = false by destruct K.
    rewrite /pctx_vbcloser /pctx_vbcloser_gen /pctx_vloc /= Hb pctx_kind_nonempty //.
    iSplitR; [iExact "Wf"|]. iSplitL "H"; [done|]. iSplitL "P".
    { iFrame. iSplit; [iPureIntro; split; [done|split; [exact (ty_vvalid_vsized _ _ _ Hvr)|rewrite -Hpm1; exact (ty_vvalid_pm_valid _ _ _ Hvr)]]|].
      by iApply (vptr_ok_pmeta_wand _ _ _ Hpm1 with "Vp"). }
    iSplitR; [by rewrite pctx_uincl_uniq|].
    iIntros (lt' r' dh' gh' D' ζl' qq R ob tπh' Hs Hf Hsz Hr Hpm' Hrok Hlsh' (? & ? & ?) Hc Hx)
      "#Hsm Oks #⧖ G' (_ & _ & P) toks VS".
    iMod ("Cl" $! lt' (lty_pat lt') r' dh' gh' (pred D') D' ζl' qq R ob tπh'
      with "[//] [//] [//] [//] [//] [//] [//] [%] [//] [//] Hsm Oks [] G' P toks VS") as "(C & #Oi' & $ & $)";
      [simpl in *; lia|..].
    { iApply (persistent_time_receipt_mono with "⧖"). simpl in *. lia. }
    have Hf': lty_fold (pctx_plug K lt') = lty_fold (pctx_plug K lt) by apply lty_fold_plug_eq'.
    iModIntro. rewrite xset_uniq. iExists D', D'. iSplit; [iPureIntro; simpl in *; lia|].
    rewrite /= uniq_bor_current_set uniq_bor_thin_ptr_set uniq_bor_ξi_set Hf' Hpm //.
    iSplit; [iPureIntro; by rewrite Hpm1|]. rewrite lty_pat_plug. iFrame "⧗ TIME Oi' Incl".
    iSplit; [iPureIntro; erewrite ty_vvalid_pmeta; [exact Hvr|];
      (rewrite /prfn_pmeta in Hpm Hpm1; by rewrite (Hpm ob r') ?Hpm1)|].
    iSplit; [iApply (vptr_ok_pmeta_wand with "Vp");
      (rewrite /prfn_pmeta in Hpm Hpm1; by rewrite (Hpm ob r') ?Hpm1)|].
    iExists (pred D'), D'. iSplit; [iPureIntro; simpl in *; lia|].
    rewrite /ltype_own lty_pat_plug. iFrame "C".
  Qed.

  Lemma vroot_bacc_uniq (xb: bool) {𝔅 𝔄'} κ (K: pctx 𝔅 𝔄') `{!PctxNoShr K} `{!PctxSwf K} (lt: lty 𝔅) r x ζm D
      tid v E G :
    hole_xhook xb → pctx_uok (PUniq κ K) lt → lazyE ⊆ E → Timeless G →
    prfn_pmeta r = syn_pmeta (pctx_get (PUniq κ K) x) → prfn_lshape lt r → hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft (PUniq κ K) false]) -∗ G -∗
    £(pctx_vacc_cred (PUniq κ K) D) -∗
    vroot_own (pctx_plug (PUniq κ K) lt) (pctx_vrfn (PUniq κ K) x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb (PUniq κ K) lt r x ζm D tid v E G.
  Proof.
    rename select (PctxNoShr _) into HK. rename select (PctxSwf _) into HW. intros Hk [Hu1 Hu] ?? Hpm Hlsh Hxp.
    destruct K; [|by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd
      |by apply vroot_bacc_uniq_cpd|done|done|by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd
      |by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd
      |by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd|by apply vroot_bacc_uniq_cpd].
    by apply vroot_bacc_uniq_hole.
  Qed.

  (** The access of mode [xb] (given [hole_xhook xb]) to the hole of a context whose first step
      is the root pointer, at byte trees (the hole at its fat position, [pctx_vfat]), for a hole
      that is not a whole part of a slice place ([pctx_hnsl]), in a well-formed place, with a
      guard of [pctx_olft K false]. *)
  Lemma vroot_bacc_gen_olft_m (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    hole_xhook xb → pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft K false]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb K lt r x ζm D tid v E G.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HK.
    intros Hk Hh Hwf. have HW : PctxSwf K := pctx_swf_of_wf K (PctxNoShr0:=HK) lt Hh Hwf. have Hu := pctx_uok_of_wf K lt Hwf.
    destruct K as [| |𝔅 𝔄' ? n K| |𝔅 𝔄' κ K| | | | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka| ]; try done.
    - have ? : PctxNoShr K := HK. have ? : PctxSwf K := HW.
      intros ?? Hpm Hlsh Hxp. by apply vroot_bacc_own.
    - have ? : PctxNoShr K := HK. have ? : PctxSwf K := HW.
      intros ?? Hpm Hlsh Hxp. by apply vroot_bacc_uniq.
  Qed.

  Lemma vroot_bacc_gen_m (xb: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    hole_xhook xb → pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res xb K lt r x ζm D tid v E G.
  Proof.
    iIntros (????????) "LFT PROPH UNIQ #Gk". iApply (vroot_bacc_gen_olft_m xb K lt with "LFT PROPH UNIQ"); [done..|].
    iApply (guards_transitive with "Gk"). iApply pctx_lft_olft. apply pctx_no_shr_holds.
  Qed.

  (** The accesses to a sized hole, at byte trees (the flag of a fat position does not
      matter, [pctx_vbacc_res_sized]). *)
  Lemma vroot_bacc_olft_m (xb: bool) {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    hole_xhook xb → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft K false]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res_gen xb false K lt r x ζm D tid v E G.
  Proof.
    iIntros (???????) "LFT PROPH UNIQ Gk G £ Own".
    iMod (vroot_bacc_gen_olft_m xb K lt with "LFT PROPH UNIQ Gk G £ Own") as "R";
      [done|apply pctx_hnsl_sized|done..|].
    iModIntro. by iApply pctx_vbacc_res_sized.
  Qed.

  Lemma vroot_bacc_m (xb: bool) {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    hole_xhook xb → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    hole_xpre xb K lt (lty_pat lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res_gen xb false K lt r x ζm D tid v E G.
  Proof.
    iIntros (???????) "LFT PROPH UNIQ #Gk". iApply (vroot_bacc_olft_m xb K lt with "LFT PROPH UNIQ"); [done..|].
    iApply (guards_transitive with "Gk"). iApply pctx_lft_olft. apply pctx_no_shr_holds.
  Qed.

  (** The shared accesses. *)
  Lemma vroot_bacc_gen_olft {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x ζm D
      tid v E G :
    pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_olft K false]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res false K lt r x ζm D tid v E G.
  Proof. intros. iApply (vroot_bacc_gen_olft_m false K lt); first [exact hole_xhook_shared|done|by intros []]. Qed.

  Lemma vroot_bacc_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x ζm D
      tid v E G :
    pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res false K lt r x ζm D tid v E G.
  Proof. intros. iApply (vroot_bacc_gen_m false K lt); first [exact hole_xhook_shared|done|by intros []]. Qed.

  Lemma vroot_bacc {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅) r x
      ζm D tid v E G :
    lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    pctx_vbacc_res_gen false false K lt r x ζm D tid v E G.
  Proof. intros. iApply (vroot_bacc_m false K lt); first [exact hole_xhook_shared|done|by intros []]. Qed.

End vroot.

(** The last siblings of the tails of structs are [lty_pmok] below no shared reference. *)
Ltac solve_tpmok := first [assumption|by apply pctx_tpmok_c|by apply pctx_retype_tpmok].
