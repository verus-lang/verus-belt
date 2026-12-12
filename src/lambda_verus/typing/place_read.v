(** * Reading a place

  One rule, [type_read_place_instr], copies the value of a [Copy] leaf out of any place
  rooted at a value ([p ◁ₗ pctx_plug K lt], [vplace.v]), with the instruction
  [!ᶜ{ty_mty ty} (pctx_vexpr K p)] ([read_copy], a typed [Load]); the place does not
  change. The context [K] may mix fields, sums, owned pointers, unique borrows, shared
  references and resolved unique borrows in any order and nesting (the internal condition
  [pctx_read] of the accessors, that there is no resolved unique borrow below a unique borrow
  down to the first shared reference, follows from the well-formedness of the place,
  [pctx_read_of_wf]); its root step is an owned pointer (a
  place rooted at an owned location, [p ◁ₗown{n} …]), a unique borrow, a shared reference or
  a resolved unique borrow ([PctxVRoot]).

  - The readable leaves ([pctx_rleaf K lt ty κs], [lty_rleaf] of [place_res_ops.v]):
    outside a shared reference, an unblocked leaf [OfTy ty] ([κs = static]), a
    shared-blocked leaf [ShrBlocked (OfTy ty) β] ([κs = β], which must be alive) and, below no
    unique borrow or resolved unique borrow, a resolved leaf [OfRes ty] of a type with
    [ResOwn ty]; below a shared reference, any place type [lt], read at its folded type
    [ty = lty_fold lt] (the referent of a shared reference is a read-only view). Blocked
    leaves are not readable.
  - The lifetimes that must be alive ([pctx_lft K]): the enclosing unique borrows
    outside the shared part (to open the borrows), and,
    below the first shared reference or resolved unique borrow at [κ], [pctx_lft' K2 κ] (the
    lifetimes of the guarded loads of the pointers of the view, [place_pshr.v]).
  - No [Skip]: the first program step (of the address, or the load itself) gives the
    credits.

  The rule is a guarded typed [Load] ([wp_load_na_guarded_gen]) from the _read access_
  [wp_vplace_racc] (a CPS around the address [pctx_vexpr K p], with the credits of a step at
  the depth of the place): it gives the address of the leaf, a guard of its bytes (the bytes
  themselves for an owned leaf, the sharing of the leaf for a shared one), the persistent
  ownership of its value and a closer ([vplace_rcont]). The byte copies from a readable
  place ([type_memcpy_copy_place_instr] of [place_memcpy.v]) use the same access. It splits
  [K] at its first shared reference or resolved unique borrow ([pctx_read_split], with
  [pctx_app]): the part above it is accessed with [vroot_bacc] ([pctx_acc.v]), or split
  above a resolved unique borrow; below a shared reference, the shared view
  of the referent is pushed through the rest of the context ([wp_pshr_open],
  [wp_pshr_open_root] of [place_pshr.v]); below a resolved unique borrow, the view of its
  referent is accessed ([view_pctx_acc] of [place_res_ops.v]) down to the hole or to the next
  shared reference ([wp_view_racc]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor place_pshr.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util place_puniq place_res place_res_view place_res_ops struct place_slice pctx_tree bmask_plug bytes_exact lty_forget.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics factoring_props.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Readable leaves, lifetimes and the shape of the context *)

Section pctx_read.
  Context `{!typeG Σ}.

  (** The readable leaves at the hole of [K] ([lty_rleaf] of [place_res_ops.v]; a resolved
      leaf is only in the owned part of the place or in the contents of an opened node, which
      follows from the well-formedness of the place). Below a shared reference, any place type
      is readable, at its folded type. *)
  Fixpoint pctx_rleaf {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → type 𝔅 → lft → Prop :=
    match K in pctx 𝔅 𝔄 return lty 𝔅 → type 𝔅 → lft → Prop with
    | PHole => lty_rleaf
    | GPField _ _ _ K _ | POwn _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K
    | POpened _ _ _ K => pctx_rleaf K
    (* In the view of a resolved referent: a readable place that is not reserved-blocked. *)
    | PResUniq _ K => λ lt ty κs, pctx_rleaf K lt ty κs ∧ lty_not_rsv lt
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K => pctx_rleaf K
    | PShr _ _ => λ lt ty κs, ty = lty_fold lt ∧ κs = static
    end.

  (** There is no resolved unique borrow on the path, down to the first shared reference. *)
  Fixpoint pctx_no_res {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole | PShr _ _ => True
    | GPField _ _ _ K _ | POwn _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K | PUniq _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K =>
        pctx_no_res K
    | PResUniq _ _ => False
    end.

  Lemma pctx_no_res_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K3: pctx ℭ 𝔅) :
    pctx_no_shr K1 → pctx_no_res (pctx_app K1 K3) → pctx_no_res K3.
  Proof. induction K1; simpl; naive_solver. Qed.

  Lemma pctx_no_res_app_res {ℭ 𝔅 𝔄} (K1: pctx (uniq_borₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) :
    pctx_no_shr K1 → ¬ pctx_no_res (pctx_app K1 (PResUniq κ K2)).
  Proof. intros HK H. exact (pctx_no_res_app K1 (PResUniq κ K2) HK H). Qed.

  (** Below a unique borrow (outside a view), there is no resolved unique borrow. *)
  Lemma pctx_no_res_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    wp_view s = false → wp_uk s ≠ UNone → lty_wfg s (pctx_plug K lt) → pctx_no_res K.
  Proof.
    revert lt. induction K in s |- *; intros lt Hv Hk; cbn [pctx_plug pctx_no_res]; try done.
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & H & _).
      eapply IHK; [| |exact H]; [done|]. simpl. try unfold lty_wknode in *; destruct (wp_uk s), u, (hnilb la); done.
    - intros (_ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. by rewrite /= Hv.
    - intros (_ & _ & Hu & _). by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & _ & H & _). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & H). apply foldr_and_hlist_set_at in H. eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
    - intros (_ & _ & _ & _ & _ & _ & H). eapply IHK; [| |exact H]; done.
    - intros (_ & _ & _ & _ & _ & H). eapply IHK; [| |exact H]; [done|]. simpl. by try unfold lty_wknode in *; destruct (wp_uk s).
  Qed.

  Fixpoint pctx_read {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    match K with
    | PHole => True
    | PShr _ _ => True
    | GPField _ u _ K la => ltys_tpmok u la ∧ pctx_read K
    | POwn _ K | PSum _ _ _ _ K | PElem _ K | PAsArray _ _ _ K => pctx_read K
    | PUnionF _ _ _ _ _ K => pctx_nend K ∧ pctx_read K
    | PResUniq _ K => pctx_read K
    (* No resolved unique borrow below a unique borrow (an opened node is below one). *)
    | PUniq _ K | POpened _ _ _ K => pctx_no_res K ∧ pctx_read K
    | PConcatL K r _ => pctx_sstep K ∧ lty_pshape r ∧ pctx_read K
    | PConcatR l K _ => lty_pshape l ∧ pctx_sstep K ∧ pctx_read K
    | PAsSlice _ _ K => pctx_sstep K ∧ pctx_read K
    end.

  (** The condition of the read rule, from the well-formedness of the place, for a sized
      hole. *)
  Lemma pctx_read_of_wfg {𝔅 𝔄} (K: pctx 𝔅 𝔄) s (lt: lty 𝔅) :
    lty_wfg s (pctx_plug K lt) → wp_view s = false → pctx_hnsl K → pctx_read K.
  Proof.
    revert lt. induction K in s |- *; intros lt; cbn [pctx_hnsl pctx_plug pctx_read]; try done.
    - rewrite lty_wfg_struct ltys_wfg_app. intros (_ & _ & _ & _ & H & Ha) Hv Hh.
      split; [exact (ltys_wfg_tpmok s u la Hv Ha)|exact (IHK _ _ H Hv Hh)].
    - intros (_ & _ & _ & H) Hv Hh. exact (IHK _ _ H Hv Hh).
    - intros (_ & _ & _ & H) Hv Hh. exact (IHK _ _ H Hv Hh).
    - intros (_ & _ & _ & H) Hv Hh. split; [|exact (IHK _ _ H Hv Hh)].
      eapply pctx_no_res_of_wfg; [| |exact H]; [done|]. by rewrite /= Hv.
    - intros (_ & _ & _ & H) Hv Hh. exact (IHK _ _ H Hv Hh).
    - intros (_ & _ & _ & _ & H & Hr) Hv [Hst Hh].
      split_and!; [done| |exact (IHK _ _ H Hv Hh)].
      eapply lty_wfg_pshape; [| |exact Hr]; by rewrite /= ?Hv.
    - intros (_ & _ & _ & _ & Hl & H) Hv [Hst Hh].
      split_and!; [|done|exact (IHK _ _ H Hv Hh)].
      eapply lty_wfg_pshape; [| |exact Hl]; by rewrite /= ?Hv.
    - intros (_ & _ & _ & _ & H) Hv Hh. exact (IHK _ _ H Hv Hh).
    - intros (_ & _ & _ & _ & H) Hv [Hst Hh]. split; [done|exact (IHK _ _ H Hv Hh)].
    - intros (_ & _ & _ & H) Hv Hh. apply foldr_and_hlist_set_at in H.
      split; [by eapply pctx_nend_of_wfg|exact (IHK _ _ H Hv Hh)].
    - intros (_ & _ & _ & Hk & _ & _ & H) Hv Hh. split; [|exact (IHK _ _ H Hv Hh)].
      eapply pctx_no_res_of_wfg; [| |exact H]; by rewrite /= ?Hv.
    - intros (_ & _ & _ & _ & _ & H) Hv Hh. exact (IHK _ _ H Hv Hh).
  Qed.

  Lemma pctx_read_of_wf {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
    lty_wf (pctx_plug K lt) → pctx_read K.
  Proof. intros H. eapply (pctx_read_of_wfg K wpos_top lt H); [done|apply pctx_hnsl_sized]. Qed.

  (** The conditions of the read in the view of a resolved unique borrow (at the hole of
      [K1]), for a sized hole, from the well-formedness of the place. *)
  (** The referent of a resolved unique borrow has no split at [EndLength] down to its next
      pointer step ([wpos_res]). *)
  Lemma pctx_mok_res_of_wf {𝔅 𝔄 ℭ} (K1: pctx (uniq_borₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wf (pctx_plug K1 (ResUniqLty (pctx_plug K2 lt) κ)) → pctx_mok K2 false.
  Proof. intros H. apply lty_wf_plug in H. by eapply pctx_mok_res_of_wfg. Qed.

  Lemma pctx_res_view_of_wf {ℭ 𝔅 𝔄} `{!Sized ℭ} (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoShr K1} κ
      (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wf (pctx_plug K1 (ResUniqLty (pctx_plug K2 lt) κ)) → Sized 𝔅 ∧ pctx_sized K2 ∧ pctx_read K2.
  Proof.
    intros H. apply lty_wf_plug in H.
    have [??] := pctx_sized_of_wfg (PResUniq κ K2) _ lt ltac:(done) H.
    destruct H as (_ & _ & _ & H).
    have Hv : wp_view (wpos_res (pctx_pos K1)) = false.
    { rewrite /=. by apply pctx_gpos_view. }
    split_and!; [done|done|].
    eapply pctx_read_of_wfg; [exact H|exact Hv|apply pctx_hnsl_sized].
  Qed.

  (** A context is below no shared reference and no resolved unique borrow, or it is split
      at the first of them (a resolved unique borrow is below no unique borrow); the slice
      steps and the struct tails above it are well-formed. *)
  Lemma pctx_nend_app_l {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_nend (pctx_app K1 K2) → pctx_nend K1.
  Proof. induction K1 in K2 |- *; cbn [pctx_app pctx_nend]; naive_solver. Qed.

  Lemma pctx_read_split {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_read K →
    (pctx_no_shr K ∧ pctx_swf K ∧ pctx_tpmok K) ∨
    (∃ 𝔅' κ (K1: pctx (at_locₛ 𝔅') 𝔄) (K2: pctx 𝔅 𝔅'),
      K = pctx_app K1 (PShr κ K2) ∧ pctx_no_shr K1 ∧ pctx_swf K1 ∧ pctx_tpmok K1) ∨
    (∃ 𝔅' κ (K1: pctx (uniq_borₛ 𝔅') 𝔄) (K2: pctx 𝔅 𝔅'),
      K = pctx_app K1 (PResUniq κ K2) ∧ pctx_owned K1 ∧ pctx_swf K1 ∧ pctx_tpmok K1 ∧
      pctx_read K2).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' n K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l K IH px|𝔅 𝔄s w K IH|
      𝔅 𝔄s n Hn ty K IH| |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH]; simpl.
    - by left.
    - intros [Ht H]. destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + exists 𝔅', κ, (GPField Lay u lb K1 la), K2. simpl. naive_solver.
      + exists 𝔅', κ, (GPField Lay u lb K1 la), K2. simpl. naive_solver.
    - intros H. destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + by exists 𝔅', κ, (POwn n K1), K2.
      + by exists 𝔅', κ, (POwn n K1), K2.
    - intros H. destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + by exists 𝔅', κ, (PSum EL tyl i w K1), K2.
      + by exists 𝔅', κ, (PSum EL tyl i w K1), K2.
    - intros [Hs H].
      destruct (IH H) as [?|[(𝔅' & κ' & K1 & K2 & -> & ?)|(𝔅' & κ' & K1 & K2 & -> & HK1 & _)]];
        [left; naive_solver|right; left|].
      + by exists 𝔅', κ', (PUniq κ K1), K2.
      + exfalso. apply (pctx_no_res_app_res K1 κ' K2); [by apply pctx_owned_noshr|done].
    - intros _. right. left. exists 𝔄', κ, PHole, K. naive_solver.
    - intros H. right. right. exists 𝔄', κ, PHole, K. naive_solver.
    - intros (Hs & Hsh & H).
      destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + exists 𝔅', κ, (PConcatL K1 r px), K2. simpl. destruct_and!. split_and!; try done.
        by destruct (pctx_sstep_app K1 (PShr κ K2) Hs).
      + exists 𝔅', κ, (PConcatL K1 r px), K2. simpl. destruct_and!. split_and!; try done;
          by destruct (pctx_sstep_app K1 (PResUniq κ K2) Hs).
    - intros (Hsh & Hs & H).
      destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + exists 𝔅', κ, (PConcatR l K1 px), K2. simpl. destruct_and!. split_and!; try done.
        by destruct (pctx_sstep_app K1 (PShr κ K2) Hs).
      + exists 𝔅', κ, (PConcatR l K1 px), K2. simpl. destruct_and!. split_and!; try done;
          by destruct (pctx_sstep_app K1 (PResUniq κ K2) Hs).
    - intros H. destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + by exists 𝔅', κ, (PElem w K1), K2.
      + by exists 𝔅', κ, (PElem w K1), K2.
    - intros (Hs & H).
      destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + exists 𝔅', κ, (PAsSlice n ty K1), K2. simpl. destruct_and!. split_and!; try done.
        by destruct (pctx_sstep_app K1 (PShr κ K2) Hs).
      + exists 𝔅', κ, (PAsSlice n ty K1), K2. simpl. destruct_and!. split_and!; try done;
          by destruct (pctx_sstep_app K1 (PResUniq κ K2) Hs).
    - intros [Hn H]. destruct (IHK H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + apply pctx_nend_app_l in Hn.
        exists 𝔅', κ, (PUnionF UL tyl os i w K1), K2. simpl. naive_solver.
      + apply pctx_nend_app_l in Hn.
        exists 𝔅', κ, (PUnionF UL tyl os i w K1), K2. simpl. naive_solver.
    - intros [Hs H].
      destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & HK1 & _)]];
        [left; naive_solver|right; left|].
      + by exists 𝔅', κ, (POpened tyo κo κlo K1), K2.
      + exfalso. apply (pctx_no_res_app_res K1 κ K2); [by apply pctx_owned_noshr|done].
    - intros H. destruct (IH H) as [?|[(𝔅' & κ & K1 & K2 & -> & ?)|(𝔅' & κ & K1 & K2 & -> & ?)]];
        [left; naive_solver|right; left|right; right].
      + by exists 𝔅', κ, (PAsArray ka tya wa K1), K2.
      + by exists 𝔅', κ, (PAsArray ka tya wa K1), K2.
  Qed.

  Lemma pctx_rleaf_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt ty κs :
    pctx_no_shr K → pctx_rleaf K lt ty κs → lty_rleaf lt ty κs.
  Proof. induction K; simpl; naive_solver. Qed.

  Lemma pctx_rleaf_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) lt ty κs :
    pctx_rleaf (pctx_app K1 K2) lt ty κs →
    pctx_rleaf K2 lt ty κs ∨ (ty = lty_fold lt ∧ κs = static).
  Proof. induction K1 in K2 |- *; simpl; naive_solver. Qed.

  Lemma pctx_rleaf_app_shr {ℭ 𝔅 𝔄} (K1: pctx (at_locₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) lt ty κs :
    pctx_rleaf (pctx_app K1 (PShr κ K2)) lt ty κs → ty = lty_fold lt ∧ κs = static.
  Proof. by intros [[? ?]|?]%pctx_rleaf_app. Qed.

  Lemma pctx_rleaf_app_noshr {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) lt ty κs :
    pctx_no_shr K1 → pctx_rleaf (pctx_app K1 K2) lt ty κs → pctx_rleaf K2 lt ty κs.
  Proof. induction K1 in K2 |- *; simpl; try case_match; naive_solver. Qed.

  (** The lifetimes of a path through a shared reference: those above it, and those of the
      view ([pctx_lft' K2 κ], with no opened node in the view, [pctx_no_opened_shr_of_wf]). *)
  Lemma pctx_lft_app_shr {ℭ 𝔅 𝔄} (K1: pctx (at_locₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) :
    pctx_no_opened K2 →
    ⊢ pctx_lft (pctx_app K1 (PShr κ K2)) ⊑ pctx_lft K1 ⊓ pctx_lft' K2 κ.
  Proof.
    intros HK2. apply lft_incl_subseteq. rewrite /pctx_lft pctx_lft'_app /=.
    rewrite (pctx_lft'_no_opened K2 (_ ⊓ κ)) // (pctx_lft'_no_opened K2 κ) //.
    unfold meet, llft_intersect. set_solver.
  Qed.

  (** Below a resolved unique borrow. *)
  Lemma pctx_lft_app_res {ℭ 𝔅 𝔄} (K1: pctx (uniq_borₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) :
    ⊢ pctx_lft (pctx_app K1 (PResUniq κ K2)) ⊑ pctx_lft' K2 κ.
  Proof.
    rewrite /pctx_lft pctx_lft'_app /=. apply pctx_lft'_mono. unfold meet, llft_intersect.
    set_solver.
  Qed.

  Lemma pctx_lft'_slft_noshr {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_no_shr K → pctx_no_opened K → pctx_lft' K κ = pctx_slft K κ.
  Proof.
    induction K in κ |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.

  Lemma pctx_slft_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) κ :
    pctx_no_shr K1 → pctx_slft (pctx_app K1 K2) κ = pctx_slft K2 (pctx_slft K1 κ).
  Proof.
    induction K1 in K2, κ |- *; simpl; [done|auto|auto|auto| |done|done|naive_solver..].
    intros HK. auto.
  Qed.
  (** The refinement below a root pointer of a context whose hole is a leaf of the
      refinement (e.g. a shared reference). *)
  Lemma pctx_vrfn_app_leaf {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) `{!PctxVRoot K1} (K2: pctx ℭ 𝔅) x ζm r :
    (∀ y q, pctx_rfn K2 y ζm q r = inl (PlaceIn y)) →
    pctx_vrfn (pctx_app K1 K2) x ζm r = pctx_vrfn K1 x ζm (inl (PlaceIn (pctx_get K1 x))).
  Proof.
    rename select (PctxVRoot K1) into HR. intros H.
    destruct K1; try done; simpl; by rewrite ?pctx_rfn_app ?H.
  Qed.

  Lemma pctx_vrfn_app_shr {ℭ 𝔅 𝔄} (K1: pctx (at_locₛ 𝔅) 𝔄) `{!PctxVRoot K1} κ (K2: pctx ℭ 𝔅)
      x ζm r :
    pctx_vrfn (pctx_app K1 (PShr κ K2)) x ζm r =
      pctx_vrfn K1 x ζm (inl (PlaceIn (pctx_get K1 x))).
  Proof. by apply pctx_vrfn_app_leaf. Qed.
End pctx_read.

(** The condition of the internal read accesses (derived from [lty_wf] by
    [pctx_read_of_wf]), as a class for their recursive calls. *)
Existing Class pctx_read.

(** * Reading a compound place as a whole *)

Section crleaf.
  Context `{!typeG Σ}.

  Notation lown iv m := (λ 𝔅 (lt: lty 𝔅), ltype_own_gcp false false iv lt (Owned m)).

  Lemma TCHForall_of_lookup {F: syn_type → Type} {Xl} (Φ: ∀ X, F X → Prop) (xl: hlist F Xl) :
    (∀ i, Φ _ (xl +!! i)) → TCHForall Φ xl.
  Proof.
    induction xl as [|X Xl x xl IH]; intros H; constructor; [exact (H 0%fin)|].
    apply IH. intros i. exact (H (FS i)).
  Qed.

  Lemma crleaf_copy_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → Copy (lty_fold lt)) ∧
    (∀ 𝔄l lts, ltys_crleaf 𝔄l lts → ListCopy (hmap (λ _ lt, lty_fold lt) lts)) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → True) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts → HForall (λ 𝔅 ol, ∀ lt: lty 𝔅, ol = Some lt → Copy (lty_fold lt)) lts).
  Proof.
    apply lty_crleaf_comb.
    all: try (intros; simpl; first [done|by apply struct_copy|by apply array_copy|by constructor]).
    - intros 𝔄l UL tyl lts Hc _ IH. apply union_copy. apply TCHForall_of_lookup=> j.
      rewrite uftys_hlookup hmap_hlookup. move: (proj1 (HForall_hlookup_iff _ _) IH j).
      destruct (lts +!! j) as [lt|]; simpl; [intros H; by apply H|intros _; by apply TCHForall_lookup].
    - intros 𝔄 𝔄l lt lts _ ? _ IH. constructor; [by intros ? [= <-]|done].
  Qed.

  Lemma lty_crleaf_copy {𝔄} (lt: lty 𝔄) : lty_crleaf 𝔄 lt → Copy (lty_fold lt).
  Proof. apply crleaf_copy_gen. Qed.

  Lemma ltys_crleaf_copy {𝔄l} (lts: hlist lty 𝔄l) :
    ltys_crleaf 𝔄l lts → ListCopy (hmap (λ _ lt, lty_fold lt) lts).
  Proof. apply crleaf_copy_gen. Qed.

  (** The slice nodes are slice place types. *)
  Lemma slty_crleaf_sshape {𝔄} (lt: lty (sliceₛ 𝔄)) : slty_crleaf (sliceₛ 𝔄) lt → lty_sshape lt.
  Proof.
    intros H. remember (sliceₛ 𝔄) as 𝔅 eqn:H𝔅.
    induction H as [|𝔅' l r px _ H1 IH1 H2 IH2 ?]; [done|].
    injection H𝔅 as <-. split; [by apply IH1|by apply IH2].
  Qed.

  (** The guards of persistent propositions combine. *)
  Lemma guards_big_sepL_pers {A} (G: iProp Σ) F n (Ψ: nat → A → iProp Σ) (ys: list A) :
    (∀ j y, Persistent (Ψ j y)) →
    ([∗ list] j ↦ y ∈ ys, G &&{F; n}&&> Ψ j y) -∗ G &&{F; n}&&> [∗ list] j ↦ y ∈ ys, Ψ j y.
  Proof.
    intros HP. induction ys as [|y ys IH] in Ψ, HP |- *; simpl.
    - iIntros "_". iApply (guards_weaken_rhs_wand with "[]"); [iApply (guards_true _ G)|].
      iIntros "!> _". iSplit; [done|]. by iIntros.
    - iIntros "[#G1 Gs]". iDestruct (IH (λ j, Ψ (S j)) (λ j, HP (S j)) with "Gs") as "#G2".
      iApply (guards_and_point with "G1 G2"); [apply point_prop_of_pers; apply _|].
      iIntros "H". iDestruct "H" as "[#A #B]". iFrame "A B".
  Qed.

  (** The ghost ownerships of types whose slices are equal are equal. *)
  Lemma ty_gho_own_slice_ty_eq {𝔄} (T T': type 𝔄) y d g tid :
    slice_ty T = slice_ty T' → T.(ty_gho_own) y d g tid ⊣⊢ T'.(ty_gho_own) y d g tid.
  Proof.
    intros Heq. have H := f_equal (λ t: type (sliceₛ 𝔄), ty_gho_own t [y] d g tid) Heq.
    simpl in H. iSplit.
    - iIntros "A". iAssert (T.(ty_gho_own) y d g tid ∗ emp)%I with "[A]" as "A"; [by iFrame|].
      rewrite H. iDestruct "A" as "[$ _]".
    - iIntros "A". iAssert (T'.(ty_gho_own) y d g tid ∗ emp)%I with "[A]" as "A"; [by iFrame|].
      rewrite -H. iDestruct "A" as "[$ _]".
  Qed.

  (** The outputs of the compound read of a slice node at the byte tree [tπ]: for each [Copy]
      element type [ty] of which its folded type is the slice, the guards of the bytes of the
      elements (the bytes of [tπ], element by element) and a guard of their ghost ownership. *)
  Definition slice_rgrd {𝔄} (G: iProp Σ) (k k': nat)
      : type 𝔄 → ~~𝔄 → proph btree → nat → nat → thread_id → loc → iProp Σ :=
    match 𝔄 as 𝔄' return type 𝔄' → ~~𝔄' → proph btree → nat → nat → thread_id → loc → iProp Σ with
    | sliceₛ 𝔅 => λ T ys tπ d g tid l, (∀ ty: type 𝔅, ⌜T = slice_ty ty⌝ -∗ ⌜Copy ty⌝ -∗
        (∃ fbss, ⌜bt_bytes (tπ inhabitant) = concat fbss ∧
            Forall (λ fb, length fb = syn_bsize 𝔅) fbss⌝ ∗
          [∗ list] j ↦ x; fb ∈ ys; fbss, bytes_xgrd G (↑NllftG) k ty (l +ₗ (j * syn_bsize 𝔅)%nat) x fb) ∗
        (G &&{↑NllftG; k'}&&> (slice_ty ty).(ty_gho_own) ys d g tid))%I
    | _ => λ _ _ _ _ _ _ _, True%I
    end.

  (** The reads of the parts [Φ j y] of a node, one guard per part. *)
  Lemma big_sepL_cread {A} (Φ: nat → A → iProp Σ) (Out: iProp Σ → nat → A → iProp Σ)
      (φ: nat → A → Prop) ys :
    □ (∀ j y, ⌜ys !! j = Some y⌝ -∗ Φ j y -∗ ⌜φ j y⌝ ∗ ∃ R, ⌜Timeless R⌝ ∗ R ∗ (R -∗ Φ j y) ∗
      □ ∀ G2, (G2 &&{↑NllftG}&&> R) -∗ Out G2 j y) -∗
    ([∗ list] j ↦ y ∈ ys, Φ j y) -∗ ⌜∀ j y, ys !! j = Some y → φ j y⌝ ∗ ∃ R, ⌜Timeless R⌝ ∗ R ∗
      (R -∗ [∗ list] j ↦ y ∈ ys, Φ j y) ∗
      □ ∀ G2, (G2 &&{↑NllftG}&&> R) -∗ [∗ list] j ↦ y ∈ ys, Out G2 j y.
  Proof.
    iIntros "#H". iInduction ys as [|y ys] "IH" forall (Φ Out φ); simpl.
    - iIntros "_". iSplit; [iPureIntro; by intros ??|]. iExists True%I.
      iSplit; [iPureIntro; apply _|]. iSplit; [done|].
      iSplit; [by iIntros|]. by iIntros "!> % _".
    - iIntros "[P Ps]".
      iDestruct ("H" $! 0%nat y with "[//] P") as (Hφ1 R1 ?) "(R1 & Cl1 & #O1)".
      iDestruct ("IH" $! (λ j, Φ (S j)) (λ G j, Out G (S j)) (λ j, φ (S j)) with "[] Ps")
        as (Hφ2 R2 ?) "(R2 & Cl2 & #O2)".
      { iIntros "!>" (j y' ?). by iApply ("H" $! (S j)). }
      iSplit; [iPureIntro; by intros [|j] y' Hj; [injection Hj as <-|apply Hφ2]|].
      iExists (R1 ∗ R2)%I. iSplit; [iPureIntro; apply _|]. iFrame "R1 R2". iSplitL "Cl1 Cl2".
      { iIntros "[R1 R2]". iSplitL "Cl1 R1"; [by iApply "Cl1"|by iApply "Cl2"]. }
      iIntros "!>" (G2) "#GR". iSplitL.
      + iApply "O1". iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l.
      + iApply "O2". iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r.
  Qed.

  (** The same for the parts [Φ j y b] of a node at byte trees [bs]. *)
  Lemma big_sepL2_cread {A B} (Φ: nat → A → B → iProp Σ) (Out: iProp Σ → nat → A → B → iProp Σ)
      (φ: nat → A → B → Prop) ys bs :
    □ (∀ j y b, ⌜ys !! j = Some y⌝ -∗ Φ j y b -∗ ⌜φ j y b⌝ ∗ ∃ R, ⌜Timeless R⌝ ∗ R ∗
      (R -∗ Φ j y b) ∗ □ ∀ G2, (G2 &&{↑NllftG}&&> R) -∗ Out G2 j y b) -∗
    ([∗ list] j ↦ y; b ∈ ys; bs, Φ j y b) -∗
    ⌜∀ j y b, ys !! j = Some y → bs !! j = Some b → φ j y b⌝ ∗ ∃ R, ⌜Timeless R⌝ ∗ R ∗
      (R -∗ [∗ list] j ↦ y; b ∈ ys; bs, Φ j y b) ∗
      □ ∀ G2, (G2 &&{↑NllftG}&&> R) -∗ [∗ list] j ↦ y; b ∈ ys; bs, Out G2 j y b.
  Proof.
    iIntros "#H". iInduction ys as [|y ys] "IH" forall (Φ Out φ bs); simpl.
    - iIntros "Hn". iDestruct (big_sepL2_nil_inv_l with "Hn") as %->.
      iSplit; [iPureIntro; by intros ???|]. iExists True%I.
      iSplit; [iPureIntro; apply _|]. iSplit; [done|].
      iSplit; [by iIntros|]. by iIntros "!> % _".
    - iIntros "P". iDestruct (big_sepL2_cons_inv_l with "P") as (b bs' ->) "[P Ps]".
      iDestruct ("H" $! 0%nat y b with "[//] P") as (Hφ1 R1 ?) "(R1 & Cl1 & #O1)".
      iDestruct ("IH" $! (λ j, Φ (S j)) (λ G j, Out G (S j)) (λ j, φ (S j)) with "[] Ps")
        as (Hφ2 R2 ?) "(R2 & Cl2 & #O2)".
      { iIntros "!>" (j y' b' ?). by iApply ("H" $! (S j)). }
      iSplit; [iPureIntro; by intros [|j] y' b' Hj Hb;
        [injection Hj as <-; injection Hb as <-|apply Hφ2]|].
      iExists (R1 ∗ R2)%I. iSplit; [iPureIntro; apply _|]. iFrame "R1 R2". iSplitL "Cl1 Cl2".
      { iIntros "[R1 R2]". iSplitL "Cl1 R1"; [by iApply "Cl1"|by iApply "Cl2"]. }
      iIntros "!>" (G2) "#GR". iSplitL.
      + iApply "O1". iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l.
      + iApply "O2". iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r.
  Qed.

  Local Instance struct_vpad_atb_timeless bk L u 𝔄l pm l bs :
    Timeless (struct_vpad_atb bk L u 𝔄l pm l bs).
  Proof.
    destruct bk; rewrite /struct_vpad_atb ?/struct_vpad_at ?/pad_own_at /pad_own_atb; destruct u; apply _.
  Qed.

  (** The move rights of the cells of a value without zero-sized cells are in its range, and
      there are none for a type without cells. *)
  Lemma mfp_bytes_frz_g_syn {𝔄} (ty: type 𝔄) l x fbs :
    syn_nozcell 𝔄 →
    mfp (bytes_frz_g ty l x fbs) (λ k, ¬ syn_nocell 𝔄 ∧ lrange l (syn_bsize 𝔄) k).
  Proof.
    intros Hnz. destruct (ty.(ty_fval) x) as [fv|] eqn:Hfv; last first.
    { apply (mfp_proper False%I); [|apply mfp_pers; apply _].
      rewrite /bytes_frz_g. iSplit; [by iIntros "[]"|]. iIntros "[_ (%R & %fv & (_ & _ & %Hf) & _)]".
      by rewrite Hfv in Hf. }
    eapply mfp_proper.
    { symmetry. trans (gcells l (ty_mty ty) fv ∗
        ⌜loc_aligned l (ty_align ty) ∧ ∃ R, ty_fbytes R ty x fbs ∧ reg_wf R⌝)%I; [|done].
      rewrite /bytes_frz_g. iSplit.
      - iIntros "[%Hal (%R & %fv' & (%Hfb & %HR & %Hfv') & C)]". rewrite Hfv in Hfv'.
        injection Hfv' as <-. iFrame. iPureIntro. split; [done|]. by exists R.
      - iIntros "[C [%Hal (%R & %Hfb & %HR)]]". iSplit; [done|]. iExists R, fv. by iFrame. }
    eapply mfp_mono; [|apply mfp_sep; [apply mfp_gcells|apply (mfp_pers _ (λ _, False)); apply _]].
    iIntros "[_ [%Hal (%R & %Hfb & %HR)]] !%".
    destruct Hfb as [Hlen (fv' & Hfv' & Hrep)]. rewrite Hfv in Hfv'. injection Hfv' as <-.
    have Hb := frepr_mcells_bound _ _ _ _ HR Hrep.
    rewrite -(ty_fval_eq ty) in Hfv.
    have Hz := syn_nozcell_mcells _ Hnz x fv Hfv. rewrite (ty_mty_eq ty) in Hz.
    intros k [(c & Hc & ->)|[]]. split.
    - intros Hn. have Hcs := frepr_mcells_ids _ _ _ _ Hrep.
      rewrite (syn_fval_nocell_cells x fv Hn Hfv) in Hcs.
      apply elem_of_list_lookup in Hc as [i Hi].
      have Hl0 := f_equal length Hcs. rewrite length_fmap /= in Hl0. apply lookup_lt_Some in Hi. lia.
    - exists c.1.1. split; [|done]. rewrite -(ty_bsize_eq ty) -Hlen.
      have Hzc := proj1 (Forall_forall _ _) Hz c Hc. have Hbc := proj1 (Forall_forall _ _) Hb c Hc.
      specialize (Hbc Hzc). lia.
  Qed.

  (** A lifetime of the intersection [κs] is outlived by it. *)
  Lemma foldr_inter_incl_1 (κs: list lft) i κ' :
    κs !! i = Some κ' → ⊢ foldr (λ κ κ', κ ⊓ κ') static κs ⊑ κ'.
  Proof.
    revert i. induction κs as [|κ0 κs IH]; intros [|i] Hi; simpl in Hi; try done.
    - injection Hi as <-. iApply llftl_intersect_incl_l.
    - iApply llftl_incl_trans; [iApply llftl_intersect_incl_r|]. by iApply IH.
  Qed.

  Notation lbown bk iv m := (λ 𝔅 (lt: lty 𝔅), ltype_obownb bk false false false iv lt m).

  (** The access to a compound place at its byte tree [tπ] in [Owned m] mode, at a backend
      [bk], for a read: its refinement has no mask; [R], the
      owned bytes of its unblocked leaves and paddings (and the slots of the storages of its
      unions), is taken out (and gives back the place at the same tree); any [G2] that guards [R]
      and the lifetime [lty_rlft lt] guards the bytes of the place (at its folded type), which are
      the bytes of [tπ], and its ghost ownership (from the shared-blocked leaves and, with [m]
      laters, the unblocked ones). *)
  Definition crleaf_bstmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ bk (iv: bool) m y ζm q tπ d g tid l, syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
      ⊢ bk_wf bk -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l -∗
      ⌜∀ n π, prfn_bmask (lty_rfn lt y ζm q) n π = replicate n None⌝ ∗
      ∃ R, ⌜Timeless R⌝ ∗ R ∗
        (R -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l) ∗
        □ ∀ G2, (G2 &&{↑NllftG}&&> @[lty_rlft lt]) -∗ (G2 &&{↑NllftG}&&> R) -∗
          bytes_xgrd G2 (↑NllftG) (g+1) (lty_fold lt) l y (bt_bytes (tπ inhabitant)) ∗
          (G2 &&{↑NllftG; g+1+m}&&> (lty_fold lt).(ty_gho_own) y d g tid).

  (** [crleaf_bstmt] for the compound places; the fields of a struct give the guards of their
      bytes ([fields_frz_xgrd]), the slice nodes those of their elements ([slice_rgrd]). *)
  Lemma crleaf_bread_gen :
    (∀ 𝔄 lt, lty_crleaf 𝔄 lt → crleaf_bstmt lt) ∧
    (∀ 𝔄l lts, ltys_crleaf 𝔄l lts → ∀ bk (iv: bool) m ζm q j ys offs tπs d g tid l,
      forallb syn_sized 𝔄l → length offs = length 𝔄l →
      (∀ k (o: nat) 𝔅, offs !! k = Some o → 𝔄l !! k = Some 𝔅 → ptr_valid_range (l +ₗ o) (syn_bsize 𝔅)) →
      ⊢ bk_wf bk -∗ fields_bnode offs (hmap (lbown bk iv m) lts) (hcmap (λ _ lt, lty_pat lt) lts)
          (fields_rfn ζm q lts j ys) tπs d g tid l -∗
      ⌜pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) (fields_rfn ζm q lts j ys)⌝ ∗
      ∃ R, ⌜Timeless R⌝ ∗ R ∗ (R -∗ fields_bnode offs (hmap (lbown bk iv m) lts)
          (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j ys) tπs d g tid l) ∗
        □ ∀ G2, (G2 &&{↑NllftG}&&> @[foldr (λ κ κ', κ ⊓ κ') static (hcmap (λ _ lt, lty_rlft lt) lts)]) -∗
          (G2 &&{↑NllftG}&&> R) -∗
          fields_frz_xgrd G2 (↑NllftG) (g+1) l offs (hmap (λ _ lt, lty_fold lt) lts) ys
            ((λ tπ, bt_bytes (tπ inhabitant)) <$> tπs) ∗
          (G2 &&{↑NllftG; g+1+m}&&>
            (fields_ty (hmap (λ _ lt, lty_fold lt) lts)).(ty_gho_own) ys d g tid)) ∧
    (∀ 𝔄 lt, slty_crleaf 𝔄 lt → ∀ bk (iv: bool) m y ζm q tπ d g tid l,
      (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) → ptr_valid_range l (syn_vbsize y) →
      ⊢ bk_wf bk -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l -∗
      ⌜rfn_snone (lty_rfn lt y ζm q)⌝ ∗
      ∃ R, ⌜Timeless R⌝ ∗ R ∗
        (R -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l) ∗
        □ ∀ G2, (G2 &&{↑NllftG}&&> @[lty_rlft lt]) -∗ (G2 &&{↑NllftG}&&> R) -∗
          slice_rgrd G2 (g+1) (g+1+m) (lty_fold lt) y tπ d g tid l) ∧
    (∀ 𝔄l lts, ultys_crleaf 𝔄l lts →
      HForall (λ 𝔅 ol, ∀ lt, ol = Some lt → syn_nozcell 𝔅 ∧ lty_crleaf 𝔅 lt ∧ crleaf_bstmt lt) lts).
  Proof.
    apply lty_crleaf_comb.
    - (* An unblocked leaf: its bytes are taken out. *)
      intros 𝔄 ty ? bk iv m y ζm q tπ d g tid l Hs Hv. have ? : Sized 𝔄 := Hs.
      iIntros "#Wf (%bπ & %Ht & Own)". iDestruct "Own" as (x fbs -> Hb) "[Pt #Gho]".
      iSplit; [iPureIntro; intros n π; by rewrite /= prfn_bmask_inl|].
      iExists (bkfrz bk ty l y fbs). iSplit; [iPureIntro; apply _|]. iFrame "Pt". iSplitR.
      { iIntros "Pt". iExists bπ. iSplit; [done|]. iExists y, fbs. by iFrame "Pt Gho". }
      iIntros "!>" (G2) "_ #GR". iSplit.
      + iSplit; [by rewrite ty_bsize_eq|]. rewrite Ht /= Hb.
        iApply (lguards_weaken_later _ _ _ 0); [lia|].
        rewrite bkfrz_b. iApply (guards_bytes_frz_b with "Wf GR"). solve_ndisj.
      + iDestruct (guards_include_pers_simple _ (↑NllftG) (g+1) with "Gho") as "G1".
        iDestruct (guards_later_absorb_n with "G1") as "G1'".
        iApply (guards_transitive_right with "[] G1'"). iApply guards_true.
    - (* A shared-blocked place: its sharing guards its bytes and its ghost ownership. *)
      intros 𝔄 lt β ? Hsh bk iv m y ζm q tπ d g tid l Hs Hv. have ? : Sized 𝔄 := Hs.
      destruct (lty_ofty_case lt) as [[ty ->]|Hn]; last first.
      { (* A compound place: the shared view of its folded type, at its node. *)
        have He : ∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_nozcell 𝔅 by intros ? ->; apply syn_sized_slice in Hs.
        rewrite /= Hn /=. iIntros "_ (Fa & #V & Inh)".
        iDestruct "V" as (y' fbs Hy' Hfb) "[#V' #Z']".
        iSplit; [iPureIntro; intros n π; exact (prfn_sval_bmask _ _ n π Hy')|].
        have ? := lty_rfn_sval_exact lt Hsh (or_introl Hs) He _ _ _ _ Hy'. subst y'.
        iEval (rewrite shr_view_sized) in "V'". iDestruct "V'" as "(Pt & Shr)".
        iExists True%I. iSplit; [iPureIntro; apply _|]. iSplitR; [done|]. iSplitL "Fa Inh".
        { iIntros "_". iFrame "Fa Inh". iExists y, fbs. do 2 (iSplit; [done|]).
          rewrite shr_view_sized. by iFrame "Pt Shr Z'". }
        iIntros "!>" (G2) "#Gl _". iSplit.
        + rewrite (Hfb Hs inhabitant) vbytes_xgrd_sized.
          iApply (bytes_xgrd_later_mono _ _ 1); [lia|]. iApply (bytes_xgrd_trans_r with "Gl Z'").
        + iDestruct (copy_shr with "Shr") as "#GG".
          iApply (lguards_weaken_later _ _ _ (g+1)); [lia|]. iApply (guards_transitive_right with "Gl GG"). }
      iIntros "_ (%bπ & %Ht & Own)".
      iDestruct "Own" as (x fbs -> Hbπ) "(#Hpb & #GPt & #Shr & Inh)".
      iSplit; [iPureIntro; intros n π; by rewrite /= prfn_bmask_inl|].
      iExists True%I. iSplit; [iPureIntro; apply _|]. iSplitR; [done|]. iSplitL "Inh".
      { iIntros "_". iExists bπ. iSplit; [done|]. iExists y, fbs. by iFrame "GPt Shr Inh Hpb". }
      iIntros "!>" (G2) "#Gl _". iDestruct "GPt" as "[%Hvr GP]". iSplit.
      + iSplit; [done|]. rewrite Ht /= Hbπ. iApply (lguards_weaken_later _ _ _ 1); [lia|].
        iApply (guards_transitive_right with "Gl GP").
      + iDestruct (copy_shr with "Shr") as "#GG".
        iApply (lguards_weaken_later _ _ _ (g+1)); [lia|]. iApply (guards_transitive_right with "Gl GG").
    - (* A struct: its fields and its padding. *)
      intros 𝔄l Ly lts Hl IH bk iv m y ζm q tπ d g tid l _ Hv.
      have Hnz := forallb_nocell_nozcell _ (ltys_crleaf_nocell _ Hl).
      rewrite lty_rfn_struct. cbn [ltype_obownb lty_pat pat_struct].
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk false false false iv lt m)).
      iIntros "#Wf (%tπs & %bs & %Htπ & Fs & Pd)".
      have Hb := struct_fields_bounds Ly 𝔄l.
      iDestruct (IH with "Wf Fs") as (Hm Rf ?) "(Rf & Clf & #Gf)";
        [by apply forallb_nozcell_sized|apply length_struct_offs| |].
      { intros k o 𝔅 Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hv).
        have Hf : struct_fields Ly 𝔄l !! k = Some (o, syn_mty 𝔅).
        { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
        exact (Forall_lookup_1 _ _ _ _ Hb Hf). }
      iSplit; [iPureIntro; intros n π; by apply struct_bmask_none|].
      set pm := prfn_pmeta (𝔄:=structₛ Ly 𝔄l) (inr (fields_rfn ζm q lts 0 y)).
      iExists (Rf ∗ struct_vpad_atb bk Ly false 𝔄l pm l bs)%I.
      iSplit; [iPureIntro; apply _|]. iFrame "Rf Pd". iSplitL "Clf".
      { iIntros "[Rf Pd]". iExists tπs, bs. iSplit; [done|]. iDestruct ("Clf" with "Rf") as "$". done. }
      iIntros "!>" (G2) "#Gl #GR".
      iDestruct ("Gf" $! G2 with "Gl []") as "[Fg Gg]".
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l. }
      iSplit; [|done].
      rewrite Htπ /struct_tree /bt_fill /= -list_fmap_compose.
      iApply (bytes_xgrd_struct_r with "Fg [%] [GR]"); [done|done|].
      iApply (lguards_weaken_later _ _ _ 0); [lia|].
      iApply (struct_vpad_atb_grd with "Wf"); [solve_ndisj|].
      iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r.
    - (* The slice place of an array: the guards of its elements. *)
      intros 𝔄 n ? ty lt Hcp Hfold Hs IH bk iv m y ζm q tπ d g tid l _ Hv.
      have Hnz : syn_nozcell 𝔄 by apply syn_nocell_nozcell, (@copy_nocell _ _ _ ty Hcp).
      have ? : Sized 𝔄 by apply syn_nozcell_sized.
      have Hsh := slty_crleaf_sshape _ Hs.
      iIntros "#Wf Own". iEval (rewrite ltype_obown_asslice_sshape //) in "Own".
      iDestruct "Own" as "[Own [Pd %Hal]]". rewrite syn_bsize_array in Hv.
      iDestruct (IH with "Wf Own") as (Hm R ?) "(R & Cl & #Gs)";
        [by intros ? [= <-]|by rewrite /= length_array_to_list|].
      iSplit.
      { iPureIntro. intros n' π. cbn [lty_rfn]. rewrite prfn_bmask_array;
          [|by rewrite length_lty_rfn_sshape // length_array_to_list].
        by apply smask_none. }
      iExists R. iSplit; [done|]. iFrame "R". iSplitL "Cl Pd".
      { iIntros "R". iDestruct ("Cl" with "R") as "Own".
        iEval (rewrite ltype_obown_asslice_sshape //). by iFrame "Own Pd". }
      iIntros "!>" (G2) "#Gl #GR". iDestruct ("Gs" $! G2 with "Gl GR") as "Gs'".
      rewrite /= Hfold. iDestruct ("Gs'" $! ty with "[//] [//]") as "[(%fbss & [%Hc %Hls] & #B) #G]".
      iSplit.
      + rewrite Hc. iApply bytes_xgrd_array_r; [done|by rewrite syn_align_array in Hal|done|done|done].
      + iApply (guards_weaken_rhs_wand with "G"). iIntros "!> A".
        rewrite array_ty_own_slice. iFrame "A". by iIntros.
    - (* An unfolded union: its valid fields are read in parallel at the backend of its
         storage, with the slots of the storage. The guard of its frozen bytes (the bytes of its
         byte tree) is assembled byte by byte from the guards of the bytes of the fields and,
         outside the valid fields, of the slots ([guards_big_sepL_mfp]), and from the move
         rights of the cells of the fields ([bytes_frz_g_union_fold_all]). *)
      intros 𝔄l UL tyl lts Hc Hu IH bk iv m y ζm q tπ d g tid l _ Hv.
      have Hvc := lty_crleaf_vcleaf _ (crleaf_union UL tyl lts Hc Hu).
      destruct (proj1 vcleaf_facts_gen _ _ Hvc) as (Hex & _).
      rewrite HForall_hlookup_iff in IH.
      set U := lty_fold (UnionLty UL tyl lts).
      set Tl := uftys tyl (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts).
      have HU : U = union_ty UL Tl by done.
      have HT : ∀ j lt, lts +!! j = Some lt → Tl +!! j = lty_fold lt.
      { intros j lt Hj. by rewrite /Tl uftys_hlookup hmap_hlookup Hj. }
      have HCj : ∀ j, Copy (Tl +!! j).
      { intros j. rewrite /Tl uftys_hlookup hmap_hlookup.
        move: (proj1 (HForall_hlookup_iff _ _) (proj2 (proj2 (proj2 crleaf_copy_gen)) _ _ Hu) j).
        destruct (lts +!! j); simpl; [intros H; by apply H|intros _; by apply TCHForall_lookup]. }
      destruct y as [rc ys]. rewrite lty_rfn_union. case_decide as Hpx; last first.
      { iIntros "_ Own". iEval (cbn [ltype_obownb]; rewrite /union_cnode /prfn_dummy) in "Own".
        by iDestruct "Own" as "[]". }
      cbn [fst snd] in Hpx |- *.
      set rs := uentries_rfn lts ζm q ys.
      have Hrs : ∀ j, rs -!! j = match lts +!! j, ys -!! j with
        | Some lt, Some z => Some (lty_rfn lt z ζm (fcode j ++ q)) | _, _ => None end.
      { intros j. apply uentries_rfn_lookup. }
      have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (lts +!! j).
      { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
      set p := pat_sum (lty_pat (UnionLty UL tyl lts)).
      have Hp : ∀ j lt, lts +!! j = Some lt → pat_nth p j = lty_pat lt.
      { intros j lt Hj. by rewrite /p /pat_nth /= hcmap_lookup Hj. }
      set cs := hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
        | Some lt => Some (λ bk', ltype_obownb bk' false false false false lt m) | None => None end) lts.
      set vm := hcmap (λ _ oc, bool_decide (is_Some oc)) cs.
      have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (lts +!! j).
      { intros j. rewrite /vm hcmap_lookup /cs hmap_hlookup.
        destruct (lts +!! j); simpl; split; intros Hs'; try done; by [eexists|destruct Hs']. }
      have Hexcl : ∀ k, k ∉ union_excl UL 𝔄l (ults_excl lts).
      { intros k. rewrite -(lty_excl_union UL tyl lts) Hex. apply not_elem_of_nil. }
      iIntros "#W Own". iEval (cbn [ltype_obownb]) in "Own". iEval (rewrite /union_cnode) in "Own".
      iDestruct "Own" as (Hpat Hap γ fbs tπs (Hlen & Hal & Htp & Hfr & Hcp & Htd & Hms & Hxnd) Hγ)
        "(#S & Sl & Cs)".
      rewrite -/cs -/vm in Hpat Hap Htp Hfr Htd Hxnd.
      iAssert (bk_wf (γ :: bk)) as "#W'". { iSplit; [done|]. iFrame "S W". }
      (* The valid fields, read in parallel. *)
      iDestruct (big_sepL_cread _ (λ G2 _ j, match lts +!! j, ys -!! j with
          | Some lt, Some z => (G2 &&{↑NllftG}&&> @[lty_rlft lt]) -∗
              bytes_xgrd G2 (↑NllftG) (g+1) (lty_fold lt) (l +ₗ union_off UL 𝔄l j) z
                (bt_bytes (tπs j inhabitant)) ∗
              (G2 &&{↑NllftG; g+1+m}&&> (lty_fold lt).(ty_gho_own) z d g tid)
          | _, _ => True end)%I
        (λ _ j, ∀ r, rs -!! j = Some r → ∀ n π, prfn_bmask r n π = replicate n None)
        with "[] Cs") as (Hmk0 Rc ?) "(Rc & Clc & #Gc)".
      { iIntros "!>" (k j _). rewrite /cs hmap_hlookup Hrs. have Hsomej := Hsome j.
        destruct (lts +!! j) as [lt|] eqn:Ej; last first.
        { iIntros "C". iSplit; [iPureIntro; by intros r ?|]. iExists True%I.
          iSplit; [iPureIntro; apply _|]. iSplitR; [done|]. iSplitL "C"; [by iIntros "_"|].
          by iIntros "!> % _". }
        destruct (ys -!! j) as [z|] eqn:Ez; [|by destruct (proj2 Hsomej (mk_is_Some _ _ eq_refl))].
        destruct (IH j lt Ej) as (Hnz & _ & IHj). have Hzj := syn_nozcell_sized _ Hnz.
        rewrite /uchild (Hp _ _ Ej). iIntros "C".
        iDestruct (IHj (γ :: bk) false m z ζm (fcode j ++ q) (tπs j) d g tid (l +ₗ union_off UL 𝔄l j)
          with "W' C") as (Hm R ?) "(R & Cl & #G)"; [done| |].
        { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite syn_bsize_union. apply union_off_bound. }
        iSplit; [iPureIntro; by intros r [= <-]|].
        iExists R. iSplit; [done|]. iFrame "R Cl". iIntros "!>" (G2) "GR Gl".
        iApply ("G" with "Gl GR"). }
      have Hmk : ∀ j r, rs -!! j = Some r → ∀ n π, prfn_bmask r n π = replicate n None.
      { intros j r Hr. have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
        by apply (Hmk0 i j Hi). }
      iSplit.
      { iPureIntro. intros n π. apply prfn_bmask_union_none. intros j a Ha. by apply (Hmk j a). }
      iExists (Rc ∗ bkslots γ l fbs (uslots UL 𝔄l vm (union_excl UL 𝔄l (ults_excl lts))))%I.
      iSplit; [iPureIntro; apply _|]. iFrame "Rc Sl". iSplitL "Clc".
      { iIntros "[Rc Sl]". iDestruct ("Clc" with "Rc") as "Cs".
        cbn [ltype_obownb]. rewrite /union_cnode. iSplit; [done|]. iSplit; [done|].
        iExists γ, fbs, tπs. iFrame "S Sl Cs". iPureIntro. done. }
      iIntros "!>" (G2) "#Gl #GR".
      iDestruct ("Gc" $! G2 with "[]") as "Gc'".
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l. }
      iAssert (G2 &&{↑NllftG}&&> bkslots γ l fbs (uslots UL 𝔄l vm (union_excl UL 𝔄l (ults_excl lts))))%I
        as "#GSl".
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r. }
      (* The guards of the valid fields. *)
      iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), match ys -!! j with
          | Some z => bytes_xgrd G2 (↑NllftG) (g+1) (Tl +!! j) (l +ₗ union_off UL 𝔄l j) z
                (bt_bytes (tπs j inhabitant)) ∗
              (G2 &&{↑NllftG; g+1+m}&&> (Tl +!! j).(ty_gho_own) z d g tid)
          | None => True end)%I as "#Ws".
      { iApply (big_sepL_impl with "Gc'"). iIntros "!>" (k j _) "Wj".
        have Hsomej := Hsome j.
        destruct (lts +!! j) as [lt|] eqn:Ej; last first.
        { destruct (ys -!! j); [by destruct (proj1 Hsomej (mk_is_Some _ _ eq_refl))|done]. }
        destruct (ys -!! j) as [z|] eqn:Ez; [|by destruct (proj2 Hsomej (mk_is_Some _ _ eq_refl))].
        rewrite (HT j lt Ej). iApply "Wj". iApply (guards_transitive with "Gl").
        iApply (foldr_inter_incl_1 _ (fin_to_nat j)). by rewrite hcmap_lookup Ej. }
      (* The bytes of the union. *)
      set FB := bt_bytes (tπ inhabitant).
      have Hsl : ∀ j: fin (length 𝔄l), is_Some (lts +!! j) →
          list_slice (union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) FB = bt_bytes (tπs j inhabitant).
      { intros j Hj. destruct (Htp inhabitant) as (_ & Hs' & _). apply (Hs' j). by apply Hvm. }
      have HlFB : length FB = union_size UL 𝔄l.
      { destruct (Htp inhabitant) as (HlT & _ & _). by rewrite /FB HlT Hlen. }
      have Hrc : rc = union_fchunks UL 𝔄l FB.
      { rewrite /FB (proj1 Hcp inhabitant) /prfn_uchunks. symmetry. apply popt_fold_off_id.
        intros j a acc Ha. rewrite (Hmk j a Ha). apply uover_none. }
      (* The guard of the plain bytes, byte by byte. *)
      iAssert ([∗ list] k ↦ fb ∈ FB, G2 &&{↑NllftG; g+1}&&> gfb (l +ₗ k) fb)%I as "#GB".
      { iApply big_sepL_intro. iIntros "!>" (k fb Hk).
        destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
        - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hkj].
          have Hlj := proj1 (Hvm j) Hj.
          destruct (proj2 (Hsome j) Hlj) as [z Hz].
          have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
          iDestruct (big_sepL_lookup with "Ws") as "Wj"; [done|]. rewrite Hz.
          iDestruct "Wj" as "[[_ Gj] _]".
          iApply (guards_weaken_rhs_wand with "Gj"). iIntros "!> B".
          rewrite bytes_frz_g_split. iDestruct "B" as "[Bs Bg]".
          have Hk' : bt_bytes (tπs j inhabitant) !! (k - union_off UL 𝔄l j)%nat = Some fb.
          { rewrite -(Hsl j Hlj) lookup_list_slice decide_True; [|lia].
            by rewrite (_: (union_off UL 𝔄l j + (k - union_off UL 𝔄l j) = k)%nat); [|lia]. }
          iDestruct (big_sepL_lookup_acc with "Bs") as "[B Bs]"; [exact Hk'|].
          rewrite shift_loc_assoc_nat (_: (union_off UL 𝔄l j + (k - union_off UL 𝔄l j) = k)%nat); [|lia].
          iFrame "B". iIntros "B". iFrame "Bg". by iApply "Bs".
        - have Hk1 : (k + 1 ≤ length fbs)%nat.
          { apply lookup_lt_Some in Hk. rewrite HlFB -Hlen in Hk. lia. }
          iDestruct (bkslots_grd_gfbytes _ _ _ γ bk l fbs _ k 1 with "W' GSl") as "G1";
            [solve_ndisj|done| |].
          { intros k' Hk'. rewrite /uslots decide_False; [by eexists|]. apply Hexcl. }
          destruct (Htp inhabitant) as (_ & _ & Hfk).
          have Hfb : fbs !! k = Some fb by rewrite -(Hfk k (ufirst_None _ _ _ _ Ej)).
          rewrite /list_slice (drop_S _ _ _ Hfb) /= take_0 /gfbytes big_sepL_singleton
            ?shift_loc_0 ?Nat.add_0_r.
          iApply (lguards_weaken_later with "G1"). lia. }
      iDestruct (guards_big_sepL_mfp _ _ _ (λ k fb, gfb (l +ₗ k) fb) (λ k _ k', k' = l +ₗ k)
        with "GB") as "GB'"; [intros; apply mfp_gfb|..].
      { intros i j _ _ k Hij _ _ -> Heq. apply shift_loc_inj in Heq. lia. }
      (* The guard of the move rights of the cells of the fields. *)
      pose (Ψg := (λ j: fin (length 𝔄l), match ys -!! j with
        | Some z => bytes_frz_g (Tl +!! j) (l +ₗ union_off UL 𝔄l j) z (bt_bytes (tπs j inhabitant))
        | None => True end%I) : fin (length 𝔄l) → iProp Σ).
      iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), G2 &&{↑NllftG; g+1}&&> Ψg j)%I as "#GC".
      { iApply (big_sepL_impl with "Ws"). iIntros "!>" (k j _) "Wj". rewrite /Ψg.
        destruct (ys -!! j) as [z|]; [|iApply guards_true].
        iDestruct "Wj" as "[[_ Gj] _]". iEval (rewrite bytes_frz_g_split) in "Gj".
        iApply (guards_weaken_rhs_sep_r with "Gj"). }
      iDestruct (guards_big_sepL_mfp _ _ _ (λ _ j, Ψg j)
        (λ _ j k, is_Some (ys -!! j) ∧ ¬ syn_nocell (𝔄l !!ₗ j) ∧
          lrange (l +ₗ union_off UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k) with "GC") as "GC'".
      { intros i j _. rewrite /Ψg. destruct (ys -!! j) as [z|] eqn:Ez; [|apply mfp_pers; apply _].
        have Hlj := proj1 (Hsome j) (mk_is_Some _ _ Ez). destruct Hlj as [lt Ej].
        destruct (IH j lt Ej) as (Hnz & _ & _).
        eapply mfp_mono; [|by apply mfp_bytes_frz_g_syn].
        iIntros "_ !%". intros k [Hn Hk]. split; [by eexists|done]. }
      { intros i i' j j' k Hii Hi Hi' (Hsj & Hnj & Hkj) (Hsj' & _ & Hkj').
        have Hjj : j ≠ j'. { intros ->. apply Hii. by eapply NoDup_lookup; [apply NoDup_fin_enum|..]. }
        have Hv1 := proj2 (Hvm j) (proj1 (Hsome j) Hsj).
        have Hv2 := proj2 (Hvm j') (proj1 (Hsome j') Hsj').
        apply (lrange_disj l _ _ _ _ (Hap j j' Hjj Hv1 Hv2 Hnj) k); [done|done]. }
      iDestruct (guards_mfpk_sep with "GB' GC'") as "G3"; [apply mfpk_gfbytes| |].
      { apply mfpk_big_sepL. intros k j _. rewrite /Ψg. destruct (ys -!! j);
          [apply mfpk_bytes_frz_g|apply mfpk_pers; apply _]. }
      iAssert (G2 &&{↑NllftG; g+1}&&> bytes_frz U l (rc, ys) FB)%I as "#GU".
      { iApply (guards_weaken_rhs_point with "G3").
        { rewrite bytes_frz_g_split. apply point_prop_sep; [apply (mfpk_point _ true), mfpk_gfbytes|].
          apply (mfpk_point _ false), mfpk_bytes_frz_g. }
        rewrite bytes_frz_g_split. iIntros "[$ Gs]". rewrite Hrc HU.
        iAssert ⌜∀ j y, ys -!! j = Some y → is_Some (syn_fval y)⌝%I as %Hfv.
        { iIntros (j y Hy). have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
          iDestruct (big_sepL_lookup with "Gs") as "Gj"; [done|]. rewrite /Ψg Hy.
          iDestruct (bytes_frz_g_fval with "Gj") as %[fv Hfv]. iPureIntro. exists fv.
          by rewrite (ty_fval_eq (Tl +!! j)). }
        iApply (bytes_frz_g_union_fold_all with "[Gs]").
        + done.
        + done.
        + intros k fb Hk Hn. destruct (Htp inhabitant) as (_ & _ & Hfk).
          have Hf : ufree UL 𝔄l vm k.
          { intros j Hj. apply Hn. by apply Hsome, Hvm. }
          rewrite /FB (Hfk k Hf) in Hk. by apply (proj1 Hfr k fb Hk).
        + intros i' j Hij Hi' Hj Hc'. apply Hap; [done|by apply Hvm, Hsome|by apply Hvm, Hsome|done].
        + done.
        + iApply (big_sepL_impl with "Gs"). iIntros "!>" (k j _) "Gj". rewrite /Ψg.
          destruct (ys -!! j) as [z|] eqn:Hz; rewrite /= ?Hz /=; [|done].
          rewrite bytes_frz_g_gcont_g_ex.
          iDestruct "Gj" as (fv Hfv') "[_ Gc]". rewrite -(ty_fval_eq (Tl +!! j)) in Hfv'. rewrite Hfv' /=.
          rewrite -(ty_mty_eq (Tl +!! j)) (Hsl j); [done|]. by apply Hsome. }
      iSplit.
      + iSplit; [by rewrite ty_bsize_eq|]. done.
      + rewrite HU union_gho_own_fin. iApply guards_big_sepL_pers.
        cbn [snd].
        iApply (big_sepL_impl with "Ws"). iIntros "!>" (k j _) "Wj".
        iAssert (G2 &&{↑NllftG; g+1+m}&&> oprop (λ y, ty_gho_own (Tl +!! j) y d g tid) (ys -!! j))%I with "[Wj]" as "H"; [|iExact "H"]. destruct (ys -!! j) as [z|]; [by iDestruct "Wj" as "[_ $]"|iApply guards_true].
    - (* No fields. *)
      intros bk iv m ζm q j ys offs tπs d g tid l _ _ _. iIntros "_ %H". subst tπs.
      iSplit; [done|]. iExists True%I.
      iSplit; [iPureIntro; apply _|]. iSplitR; [done|]. iSplitR; [by iIntros "_"|].
      iIntros "!>" (G2) "_ _". iSplit; [done|]. iApply guards_true.
    - (* A field. *)
      intros 𝔄 𝔄l lt lts Hl IH Hls IHs bk iv m ζm q j ys offs tπs d g tid l Hs Hlen Hv.
      move: Hs => /andb_True [Hs1 Hs2]. destruct offs as [|o offs]; [done|]. simpl in Hlen.
      destruct tπs as [|tπ tπs]; [by iIntros "_ []"|].
      iIntros "#Wf [F Fs]".
      iDestruct (IH with "Wf F") as (Hm1 R1 ?) "(R1 & Cl1 & #G1)"; [done|by apply (Hv 0%nat)|].
      iDestruct (IHs with "Wf Fs") as (Hm2 R2 ?) "(R2 & Cl2 & #G2)";
        [done|lia|by intros k; apply (Hv (S k))|].
      iSplit; [iPureIntro; by split|].
      iExists (R1 ∗ R2)%I. iSplit; [iPureIntro; apply _|]. iFrame "R1 R2". iSplitL "Cl1 Cl2".
      { iIntros "[R1 R2]". iSplitL "Cl1 R1"; [by iApply "Cl1"|by iApply "Cl2"]. }
      iIntros "!>" (G) "#Gl #GR".
      iDestruct ("G1" $! G with "[] []") as "[B1 H1]".
      { iApply (guards_transitive with "Gl"). iApply llftl_intersect_incl_l. }
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l. }
      iDestruct ("G2" $! G with "[] []") as "[B2 H2]".
      { iApply (guards_transitive with "Gl"). iApply llftl_intersect_incl_r. }
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r. }
      cbn [hmap fields_frz_xgrd fmap list_fmap]. iSplit; [by iFrame "B1 B2"|].
      have ? := lty_crleaf_copy _ Hl.
      have ? : Copy (fields_ty (hmap (λ _ lt, lty_fold lt) lts)).
      { apply fields_copy. by apply ltys_crleaf_copy. }
      iApply (guards_and_point with "H1 H2").
      { apply point_prop_of_pers. apply _. }
      { iIntros "H". iDestruct "H" as "[#A #B]". cbn. iFrame "A B". }
    - (* An array of elements. *)
      intros 𝔄 n lt Hl IH bk iv m ys ζm q tπ d g tid l Hsz Hv.
      have Hs := Hsz 𝔄 eq_refl. have ? : Sized 𝔄 := Hs. have ? := lty_crleaf_copy _ Hl.
      iIntros "#Wf Own". iEval (cbn [ltype_obownb]; rewrite (array_bnode_rfn n lt _ ys ζm q)) in "Own".
      iDestruct "Own" as "[%Hn (%bπs & %Hbπ & Own)]".
      iDestruct (big_sepL2_length with "Own") as %Hlb.
      iDestruct (big_sepL2_cread _ (λ G2 j y b, (G2 &&{↑NllftG}&&> @[lty_rlft lt]) -∗
          bytes_xgrd G2 (↑NllftG) (g+1) (lty_fold lt) (l +ₗ (j * syn_bsize 𝔄)%nat) y
            (bt_bytes (b inhabitant)) ∗
          (G2 &&{↑NllftG; g+1+m}&&> (lty_fold lt).(ty_gho_own) y d g tid))%I
        (λ j y b, length (bt_bytes (b inhabitant)) = syn_bsize 𝔄 ∧
          ∀ n π, prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) n π = replicate n None)
        with "[] Own") as (Hφ R ?) "(R & Cl & #Gs)".
      { iIntros "!>" (j y b Hj) "Own".
        have Hvj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hv). have Hlt := lookup_lt_Some _ _ _ Hj.
          etrans; [|exact (Nat.mul_le_mono_r _ _ (syn_bsize 𝔄) Hlt)]. rewrite Nat.mul_succ_l. lia. }
        iDestruct (ltype_bown_len with "Own") as %Hlj; [by rewrite syn_vbsize_sized|].
        iDestruct (IH with "Wf Own") as (Hm R ?) "(R & Cl & #G)"; [done|done|].
        iSplit; [iPureIntro; split; [by rewrite Hlj syn_vbsize_sized|done]|].
        iExists R. iSplit; [done|]. iFrame "R Cl". iIntros "!>" (G2) "GR Gl".
        iApply ("G" with "Gl GR"). }
      have Hφy : ∀ j y, ys !! j = Some y → ∃ b, bπs !! j = Some b ∧
          length (bt_bytes (b inhabitant)) = syn_bsize 𝔄 ∧
          ∀ n π, prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) n π = replicate n None.
      { intros j y Hj. destruct (lookup_lt_is_Some_2 bπs j) as [b Hb];
          [rewrite -Hlb; by eapply lookup_lt_Some|]. exists b. split; [done|]. by apply (Hφ j y b). }
      iSplit.
      { iPureIntro. rewrite /rfn_snone /=. apply Forall_app. split.
        - apply Forall_lookup=> j r. rewrite list_lookup_imap take_ge; [|lia].
          intros (y & Hy & ->)%fmap_Some. by destruct (Hφy j y Hy) as (_ & _ & _ & ?).
        - rewrite drop_ge; [|lia]. constructor. }
      iExists R. iSplit; [done|]. iFrame "R". iSplitL "Cl".
      { iIntros "R". iDestruct ("Cl" with "R") as "Own".
        iEval (cbn [ltype_obownb]; rewrite (array_bnode_rfn n lt _ ys ζm q)). iSplit; [done|].
        iExists bπs. by iFrame "Own". }
      iIntros "!>" (G2) "#Gl #GR". iDestruct ("Gs" with "GR") as "Gs'".
      iAssert ([∗ list] j ↦ y; b ∈ ys; bπs,
          bytes_xgrd G2 (↑NllftG) (g+1) (lty_fold lt) (l +ₗ (j * syn_bsize 𝔄)%nat) y
            (bt_bytes (b inhabitant)) ∗
          (G2 &&{↑NllftG; g+1+m}&&> (lty_fold lt).(ty_gho_own) y d g tid))%I as "#Hs".
      { iApply (big_sepL2_impl with "Gs'"). iIntros "!>" (j y b _ _) "H". by iApply "H". }
      iIntros (ty Hty ?) "/=". iSplit.
      + iExists ((λ b, bt_bytes (b inhabitant)) <$> bπs). iSplit.
        { iPureIntro. split.
          - by rewrite Hbπ /elems_tree /bt_concat /= -list_fmap_compose.
          - apply Forall_fmap, Forall_lookup=> j b Hb.
            destruct (lookup_lt_is_Some_2 ys j) as [y Hy]; [rewrite Hlb; by eapply lookup_lt_Some|].
            by destruct (Hφ j y b Hy Hb) as [? _]. }
        rewrite big_sepL2_fmap_r. iApply (big_sepL2_impl with "Hs"). iIntros "!>" (j y b _ _) "[B _]".
        by rewrite (bytes_xgrd_same _ _ _ (lty_fold lt) ty).
      + iApply guards_big_sepL_pers.
        iAssert ([∗ list] j ↦ y ∈ ys, G2 &&{↑NllftG; g+1+m}&&>
          (lty_fold lt).(ty_gho_own) y d g tid)%I as "Hs'".
        { iAssert ([∗ list] j ↦ y; b ∈ ys; bπs, G2 &&{↑NllftG; g+1+m}&&>
            (lty_fold lt).(ty_gho_own) y d g tid)%I as "H".
          { iApply (big_sepL2_impl with "Hs"). iIntros "!>" (j y b _ _) "[_ $]". }
          rewrite big_sepL2_const_sepL_l. iDestruct "H" as "[_ $]". }
        iApply (big_sepL_impl with "Hs'"). iIntros "!>" (j y _) "G".
        iApply (guards_weaken_rhs_wand with "G"). iIntros "!> A".
        rewrite (ty_gho_own_slice_ty_eq (lty_fold lt) ty) //. iFrame "A". by iIntros "$".
    - (* A split slice. *)
      intros 𝔄 l0 r0 px Hlr Hl IH1 Hr IH2 Hend bk iv m ys ζm q tπ d g tid l Hsz Hv.
      have Hs := Hsz 𝔄 eq_refl. have ? : Sized 𝔄 := Hs.
      have Hs1 := slty_crleaf_sshape _ Hl. have Hs2 := slty_crleaf_sshape _ Hr.
      have F1 : lty_fatb l0 = false by apply lty_sshapeb_fatb, lty_sshapeb_sshape.
      have F2 : lty_fatb r0 = false by apply lty_sshapeb_fatb, lty_sshapeb_sshape.
      iIntros "#Wf Own". iEval (cbn [ltype_obownb]; rewrite (concat_bnode_rfn l0 r0 px _ _ ys ζm q) //) in "Own".
      iDestruct "Own" as "(%Hpx & %tπ1 & %tπ2 & %Htπ & Own1 & Own2)".
      iEval (rewrite (ltype_bown_nonleaf false l0 F1)) in "Own1".
      iEval (rewrite (ltype_bown_nonleaf false r0 F2)) in "Own2". destruct Hpx as [Hok Hk]. rewrite /= in Hv.
      iDestruct (IH1 with "Wf Own1") as (Hm1 R1 ?) "(R1 & Cl1 & #G1)"; [done| |].
      { apply (ptr_valid_range_le _ _ _ Hv). rewrite /= length_take. apply Nat.mul_le_mono_r. lia. }
      iDestruct (IH2 with "Wf Own2") as (Hm2 R2 ?) "(R2 & Cl2 & #G2)"; [done| |].
      { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite /= length_drop.
        rewrite -Nat.mul_add_distr_r (Nat.add_comm (px_len px (length ys))) Nat.sub_add //. }
      iSplit; [iPureIntro; rewrite /rfn_snone /=; by apply Forall_app|].
      iExists (R1 ∗ R2)%I. iSplit; [iPureIntro; apply _|]. iFrame "R1 R2". iSplitL "Cl1 Cl2".
      { iIntros "[R1 R2]". iDestruct ("Cl1" with "R1") as "Own1". iDestruct ("Cl2" with "R2") as "Own2".
        iEval (cbn [ltype_obownb]; rewrite (concat_bnode_rfn l0 r0 px _ _ ys ζm q) //).
        iSplit; [done|]. iExists tπ1, tπ2.
        rewrite (ltype_bown_nonleaf false l0 F1) (ltype_bown_nonleaf false r0 F2). by iFrame "Own1 Own2". }
      iIntros "!>" (G2) "#Gl #GR".
      iDestruct ("G1" $! G2 with "[] []") as "G1'".
      { iApply (guards_transitive with "Gl"). iApply llftl_intersect_incl_l. }
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_l. }
      iDestruct ("G2" $! G2 with "[] []") as "G2'".
      { iApply (guards_transitive with "Gl"). iApply llftl_intersect_incl_r. }
      { iApply (guards_transitive with "GR"). iApply guards_weaken_sep_r. }
      iIntros (ty Hty ?). cbn [slice_rgrd] in *.
      iDestruct ("G1'" $! ty with "[//] [//]") as "[(%fbss1 & [%Hc1 %Hl1] & #B1) #H1]".
      iDestruct ("G2'" $! ty with "[] [//]") as "[(%fbss2 & [%Hc2 %Hl2] & #B2) #H2]"; [by rewrite Hlr|].
      iSplit.
      + iExists (fbss1 ++ fbss2). iSplit.
        { iPureIntro. split; [by rewrite Htπ /= Hc1 Hc2 concat_app|by apply Forall_app]. }
        have Ht : length (take (px_len px (length ys)) ys) = px_len px (length ys) by rewrite length_take; lia.
        iAssert ([∗ list] k ↦ x; fb ∈ drop (px_len px (length ys)) ys; fbss2, bytes_xgrd G2 (↑NllftG) (g+1) ty
          (l +ₗ ((length (take (px_len px (length ys)) ys) + k) * syn_bsize 𝔄)%nat) x fb)%I as "B2'".
        { iApply (big_sepL2_impl with "B2"). iIntros "!>" (k x fb _ _) "B".
          rewrite Ht shift_loc_assoc_nat Nat.mul_add_distr_r. done. }
        iDestruct (big_sepL2_app with "B1 B2'") as "B". iEval (rewrite take_drop) in "B". iExact "B".
      + iApply (guards_and_point with "H1 H2"); [apply point_prop_of_pers; apply _|].
        iIntros "H". iDestruct "H" as "[#A #B]". rewrite /=.
        iApply (big_sepL_take_drop_stride (λ x (_: loc), ty_gho_own ty x d g tid) ys (px_len px (length ys)) 0 l);
          [done|]. iFrame "A B".
    - (* No union fields. *)
      constructor.
    - (* An invalid union field. *)
      intros 𝔄 𝔄l lts _ IH. constructor; [by intros ? [=]|done].
    - (* A valid union field. *)
      intros 𝔄 𝔄l lt lts Hl IH _ IHs. constructor; [|done]. intros ? [= <-].
      split_and!; [by apply syn_nocell_nozcell, (lty_crleaf_nocell lt Hl)|done|done].
  Qed.

  Lemma crleaf_bown_read {iv: bool} {𝔄} bk (lt: lty 𝔄) :
    lty_crleaf 𝔄 lt → ∀ m y ζm q tπ d g tid l, syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
    bk_wf bk -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l -∗
    ∃ R, ⌜Timeless R⌝ ∗ R ∗
      (R -∗ ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l) ∗
      □ ∀ G2, (G2 &&{↑NllftG}&&> @[lty_rlft lt]) -∗ (G2 &&{↑NllftG}&&> R) -∗
        bytes_grd G2 (↑NllftG) (g+1) (lty_fold lt) l y ∗
        (G2 &&{↑NllftG; g+1+m}&&> (lty_fold lt).(ty_gho_own) y d g tid).
  Proof.
    iIntros (H m y ζm q tπ d g tid l Hs Hv) "Wf Own".
    iDestruct (proj1 crleaf_bread_gen _ _ H bk iv with "Wf Own") as (_ R ?) "(R & Cl & #G)"; [done..|].
    iExists R. iSplit; [done|]. iFrame "R Cl". iIntros "!>" (G2) "Gl GR".
    iDestruct ("G" with "Gl GR") as "[B $]". by iApply bytes_xgrd_grd.
  Qed.
End crleaf.

(** * The access to a compound hole in [Owned] mode

  A compound hole below no shared reference ([vroot_bacc_cpd_fat]; [vroot_bacc_cpd] for a sized
  one), at its byte tree in [Owned] mode in both modes of the hole: in [Owned] mode it is
  the hole of [vroot_bacc_gen]; at the whole referent of the innermost unique borrow ([Uniq κ]
  mode, [pctx_uend K = Some κ]) the borrow of the compound body ([cpd_own]) is opened
  ([cpd_rebody_gen]), and its node (the byte-indexed interpretation of the place in [Owned 0]
  mode at a fat position, at the tree of the body) with the outer tokens of the opened nodes
  ([utok]) is the hole, in [Owned 0] mode. The closer pins the new body, at its pattern
  ([design_docs/compound-read-share.md], §6). The compound share, read and unblock use it in
  both modes. *)

Section cpd_acc.
  Context `{!typeG Σ}.

  (** The number of laters of a compound hole in [Owned] mode: those of [vroot_bacc]; none at
      the whole referent of a unique borrow (its body is in [Owned 0] mode). *)
  Definition pctx_cmode {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) : nat :=
    kind_laters (pctx_kind K (Owned 0) x).

  Lemma pctx_cmode_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) x : pctx_cmode K x ≤ pctx_dlev K.
  Proof.
    rewrite /pctx_cmode. destruct (pctx_uend K) as [κ|] eqn:Hu.
    - rewrite (pctx_kind_uniq K κ) //=. lia.
    - rewrite (pctx_kind_owned K) //=. have := pctx_hmode_le K 0. lia.
  Qed.

  Lemma pat_mix_elem κ κs κp p p' :
    κ ∈ κs → κ ⊑ κp -∗ pat_ok κp p -∗ pat_mix κs p p' -∗ pat_ok κp p'.
  Proof.
    iIntros (Hκ) "#Incl #Ok #M". rewrite /pat_ok /pat_mix.
    iApply (big_sepL_impl with "M"). iIntros "!>" (i α _) "[[%Hα _]|#Hκs]".
    - by iApply (big_sepL_elem_of with "Ok").
    - iApply (llftl_incl_trans with "[] Incl"). by iApply (big_sepL_elem_of with "Hκs").
  Qed.

  (** The flag of the hole of [vroot_bacc_cpd_fat]: the whole referent of the innermost unique
      borrow is at a fat position; otherwise the hole of [vroot_bacc_gen]. *)
  Definition pctx_cfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    if pctx_uend K is Some _ then true else pctx_vfat K.

  (** The closer of [vroot_bacc_cpd_fat]: as [pctx_vbcloser_gen], with a new compound hole
      in [Owned] mode (at the flag [vf] of a fat position), no new prophecy variables, at a byte
      tree [tπh'] that keeps the recorded bytes ([hole_ok] at [ob = None]; no condition at the
      whole referent of a unique borrow). *)
  Definition pctx_vbccloser {𝔅 𝔄} (vf: bool) (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (r: prfn 𝔅) (x: ~~𝔄)
      (ζm: blk_map) (tπh: proph btree) (bkh: bkend) (bss: list (bkend * list abyte)) (D: nat) (tid: thread_id)
      (v: val) (E: coPset) (G G': iProp Σ) : iProp Σ :=
    ∀ (lt': lty 𝔅) r' dh' gh' D' tπh',
      ⌜lty_hok K lt'⌝ -∗ ⌜lty_is_cpd lt'⌝ -∗ ⌜lty_fold lt' = lty_fold lt⌝ -∗
      ⌜lty_size lt' = lty_size lt⌝ -∗ ⌜∀ ζl, prfn_rsv r ζl → prfn_rsv r' ζl⌝ -∗
      ⌜prfn_pmeta r' = prfn_pmeta r⌝ -∗ ⌜lty_rok lt' (lty_pat lt') r'⌝ -∗ ⌜prfn_lshape lt' r'⌝ -∗
      ⌜D ≤ D' ∧ dh' + pctx_dlev K ≤ D' ∧ gh' ≤ D'⌝ -∗
      ⌜hole_ok K (pctx_kind K (Owned 0) x) None r r' tπh tπh'⌝ -∗ ⌜hole_xok K lt lt'⌝ -∗
      ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
      (⌜pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧
          pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt)⌝ ∨
        pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt')) -∗
      ⧖D' -∗ G' -∗ pctx_vbptrs K (lty_size lt) x bss -∗
      ltype_obownb bkh false false vf (pctx_hinv K false) lt' (pctx_cmode K x) (lty_pat lt') r' tπh' dh' gh' tid
        (pctx_vloc K (lty_size lt) x) ={E}=∗
      vroot_own (pctx_plug K lt') (pctx_vrfn K x ζm r') D' tid v ∗ G.

  (** The access to a compound hole that is not a whole part of a slice place ([pctx_hnsl]), at
      a fat position or not ([pctx_cfat]), at its byte tree [tπh] (at the whole referent of a
      unique borrow, the tree of its body; there the referent is aligned and its metadata is
      valid, [cpd_meta]), at the backend [bkh] of the hole ([[]] at the whole referent of a
      unique borrow), the pointer cells at their bytes. *)
  Lemma vroot_bacc_cpd_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅)
      r x ζm D tid v E G :
    lty_is_cpd lt → pctx_hnsl K → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D + 1) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    ∃ (G': iProp Σ) dh gh tπh bkh bss, ⌜Timeless G'⌝ ∗ G' ∗ (G' &&{↑NllftG}&&> G) ∗
      ⌜v = MLitV (ptr_value (pctx_vrloc K (lty_size lt) x) (pctx_vrmeta K x))⌝ ∗
      ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D ∧ pctx_in K x⌝ ∗
      ⌜pctx_uend K = None ∨
        loc_aligned (pctx_vloc K (lty_size lt) x) (syn_align 𝔅) ∧ pm_valid (prfn_pmeta r)⌝ ∗
      hole_bk false (pctx_cfat K) bkh ∗
      ltype_obownb bkh false false (pctx_cfat K) (pctx_hinv K false) lt (pctx_cmode K x) (lty_pat lt) r tπh dh gh tid
        (pctx_vloc K (lty_size lt) x) ∗
      pctx_vbptrs K (lty_size lt) x bss ∗ pctx_uincl K lt ∗
      pctx_vbccloser (pctx_cfat K) K lt r x ζm tπh bkh bss D tid v E G G'.
  Proof.
    iIntros (Hc Hh Hwf HE HG Hpm Hlsh) "#LFT #PROPH #UNIQ #Gk G [£a £1] Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Gk G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #Bk & H & P & #UI & Cl)"; [done..|solve_lshape|].
    rewrite /pctx_vbccloser /pctx_cmode /pctx_cfat. iEval (rewrite /pctx_vbcloser_gen) in "Cl".
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { (* [Owned] mode: the hole of [vroot_bacc_gen]. *)
      iEval (rewrite (pctx_kind_owned K 0 x Hu) /hole_bown) in "H".
      iEval (rewrite (pctx_kind_owned K 0 x Hu) /hole_bown) in "Cl".
      rewrite (pctx_kind_owned K 0 x Hu) /=.
      iModIntro. iExists G', dh, gh, tπh, bkh, bss. iFrame "G' G'G P H Bk UI". iSplit; [done|]. iSplit; [done|].
      iSplit; [done|]. iSplit; [by iLeft|].
      iIntros (lt' r' dh' gh' D' tπh' Hok _ Hf Hsz Hr Hpm' Hrok Hlsh' Hd Hbc Hxo) "Hsm Oks ⧖ G' P H'".
      iMod ("Cl" $! lt' r' dh' gh' D' [] 1%Qp True%I None tπh'
        with "[//] [//] [//] [%] [//] [//] [//] [//] [//] [//] Hsm Oks ⧖ G' P [] [H']") as "($ & $ & _)".
      { intros ζl. rewrite app_nil_r. apply Hr. }
      { done. }
      { iIntros "_ !>". by iFrame "H'". }
      done. }
    (* The whole referent of the innermost unique borrow: its compound body. *)
    iEval (rewrite (pctx_kind_uniq K κ 0 x Hu) /hole_bown) in "H".
    iEval (rewrite (pctx_kind_uniq K κ 0 x Hu) /hole_bown) in "Cl".
    rewrite (pctx_kind_uniq K κ 0 x Hu) /=.
    iEval (rewrite ltype_own_gcp_uniq ltype_own_uniq_iv ltype_own_uniq_cpd //) in "H". iDestruct "H" as "[[%Hufeq C] U]".
    iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "G'G Gk"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Hu"). by iApply pctx_lft_uend. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (lty_fold lt)])%I as "#Hty".
    { iApply (guards_transitive with "Hu"). by iApply (pctx_lft_uincl_fold with "UI"). }
    iMod (cpd_rebody_gen with "LFT PROPH UNIQ Hκ H1 C")
      as (κp x₀p bπ) "(%Hcm & #Mo & #Inclp & #Ok & Upd & Close)"; [done|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & _ & %tπ0 & _ & N)"; [done|].
    iModIntro. iExists (fractional.half γh), dh, gh, tπ0, [], bss. iSplit; [iPureIntro; apply _|].
    iFrame "H2 P UI". iSplitR; [iApply (guards_transitive with "Gh G'G")|].
    iSplit; [done|]. iSplit; [done|].
    iSplit; [iRight; iPureIntro; destruct Hcm as (Hm & Hv & Hal); rewrite ty_align_eq in Hal; rewrite Hm; by split|].
    iSplitR; [iSplit; [done|]; iSplit; [done|]; iApply bk_wf_nil|].
    iSplitL "N U".
    { rewrite (pctx_uend_hinv K κ false Hu) ltype_obown_split -utok_false. iFrame "U N". }
    iIntros (lt' r' dh' gh' D' tπh' Hok Hc' Hf Hsz Hr Hpm' Hrok Hlsh' Hd _ _) "#Hsm #Oks #⧖ H2 P H'".
    have Hs' : lty_uok URoot lt' := lty_hok_uend K κ lt' Hu Hok.
    rewrite (pctx_uend_hinv K κ false Hu).
    iEval (rewrite ltype_obown_split -utok_false) in "H'".
    iDestruct "H'" as "[N' U']".
    iAssert (▷ pat_ok κp (lty_pat lt'))%I as "#Ok'".
    { iDestruct "Oks" as "[[%Hsub _]|#Mix]".
      - iNext. by iApply (pat_ok_sub with "Ok").
      - iNext. iApply (pat_mix_elem with "Inclp Ok Mix"). by apply pctx_uend_ulfts. }
    iAssert (pctx_vbptrs K (lty_size lt) x bss ∗
      ⌜ptr_valid_range (pctx_vloc K (lty_size lt) x) (syn_vbsize (pctx_get K x))⌝)%I
      with "[P]" as "[P %Hvp]".
    { iDestruct (pctx_vbptrs_uend_valid K κ (lty_size lt) x bss Hu with "P") as %?.
      by iFrame "P". }
    have Hvb : ptr_valid_range (pctx_vloc K (lty_size lt) x) (syn_vbsize (prfn_wit r')).
    { rewrite (syn_vbsize_pmeta (prfn_wit r') (pctx_get K x)); [exact Hvp|].
      by rewrite -/(prfn_pmeta r') Hpm' Hpm. }
    iMod (ltype_bown_obs_keep _ URoot with "[] N'") as "(#Hb & %Hbd & N')";
      [done|by apply lty_uok_bok|done|by iApply (prfn_mobs_change with "Hsm Mo")|].
    iMod ("Close" $! (ltype_obown true false true false lt' 0) (lty_pat lt') r' dh' gh' [] 1%Qp True%I
      with "[%] [//] Hsm [] [N']") as "(C' & H1 & _)".
    { intros ζl. rewrite app_nil_r. apply Hr. }
    { done. }
    { iIntros "_ !>". iExists tπh'. iFrame "Hb". iSplitR; [done|]. iSplitR; [done|].
      iSplitL; [|done]. iNext. rewrite -Hf.
      iApply (cpd_contents_eager_fat with "LFT PROPH UNIQ Ok' [] Hb N'"); [done| |].
      - right. split; [done|]. rewrite Hf. by eapply cpd_meta_change.
      - iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G'"; [done|].
    iMod ("Cl" $! lt' r' dh' gh' D' [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [//] [//] [//] [//] [//] [%] Hsm Oks ⧖ G' P [] [C' U']") as "($ & $ & _)".
    { intros ζl. rewrite app_nil_r. apply Hr. }
    { intros Hx. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. rewrite ltype_own_gcp_uniq ltype_own_uniq_cpd //.
      iFrame "U'". rewrite Hf. iFrame "C'". iPureIntro. by apply lty_feq_ufeq, (lty_uok_feq _ URoot). }
    done.
  Qed.

  (** The same for a sized hole (the flag of a fat position does not matter). *)
  Lemma vroot_bacc_cpd {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (lt: lty 𝔅)
      r x ζm D tid v E G :
    lty_is_cpd lt → lty_wf (pctx_plug K lt) →
    lazyE ⊆ E → Timeless G → prfn_pmeta r = syn_pmeta (pctx_get K x) → prfn_lshape lt r →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D + 1) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v ={E}=∗
    ∃ (G': iProp Σ) dh gh tπh bkh bss, ⌜Timeless G'⌝ ∗ G' ∗ (G' &&{↑NllftG}&&> G) ∗
      ⌜v = MLitV (ptr_value (pctx_vrloc K (lty_size lt) x) (pctx_vrmeta K x))⌝ ∗
      ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D ∧ pctx_in K x⌝ ∗ bk_wf bkh ∗
      ltype_obownb bkh false false false (pctx_hinv K false) lt (pctx_cmode K x) (lty_pat lt) r tπh dh gh tid
        (pctx_vloc K (lty_size lt) x) ∗
      pctx_vbptrs K (lty_size lt) x bss ∗ pctx_uincl K lt ∗
      pctx_vbccloser false K lt r x ζm tπh bkh bss D tid v E G G'.
  Proof.
    iIntros (Hc Hwf HE HG Hpm Hlsh) "LFT PROPH UNIQ Gk G £ Own".
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Gk G £ Own")
      as (G' dh gh tπh bkh bss) "(% & G' & G'G & % & % & _ & (%Hvf & _ & #Wf) & H & P & #UI & Cl)";
      [done|apply pctx_hnsl_sized|done..|solve_lshape|].
    iModIntro. iExists G', dh, gh, tπh, bkh, bss. iFrame "G' G'G P Wf UI". iSplit; [done|]. iSplit; [done|].
    iSplit; [done|]. rewrite ltype_obownb_unfat //. iFrame "H".
    iIntros (lt' r' dh' gh' D' tπh' ?????????? Hd) "Hsm Oks ⧖ G' P H'".
    iApply ("Cl" with "[//] [//] [//] [//] [//] [//] [//] [//] [//] [//] [//] Hsm Oks ⧖ G' P").
    by rewrite ltype_obownb_unfat.
  Qed.
End cpd_acc.

(** * The read access *)

Section read_acc.
  Context `{!typeG Σ}.

  (** The continuation of a read access to the leaf at the hole of [K], of the place
      [p ◁ₗ pctx_plug K lt] at [(x, ζm)]: the address [l] of the leaf, a guarded access
      (by [G2], with [dd] laters) to the bytes of its value, a value of [ty], the
      (persistent: [Copy]) ownership of the value, and a closer that gives back the place,
      unchanged, from [G2]. *)
  Definition vplace_rcont {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) (ty: type 𝔅) (x: ~~𝔄)
      (ζm: blk_map) (D: nat) (tid: thread_id) (v: val) (E: coPset) (G: iProp Σ)
      (Φ: val → iProp Σ) : iProp Σ :=
    ∀ (l: loc) (G2: iProp Σ) dd dh gh,
      ⌜is_Some (ty.(ty_val) (pctx_get K x)) ∧ dh ≤ D ∧ gh ≤ D⌝ -∗
      bytes_grd G2 (↑naN) dd ty l (pctx_get K x) -∗ G2 -∗ £(2 * dd) -∗
      ty.(ty_gho_own) (pctx_get K x) dh gh tid -∗
      (G2 ={E}=∗ vplace_at (pctx_plug K lt) (x, ζm) D tid v ∗ G) -∗ Φ #l.

  (** The value of the bytes of a leaf without cells at a backend. *)
  Lemma bkfrz_val {𝔄} `{!NoCell 𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs -∗ ⌜is_Some (ty.(ty_val) x)⌝.
  Proof.
    rewrite bkfrz_b. iIntros "(_ & %R & %fv & _ & [_ [_ %Hf]] & _)". iPureIntro.
    rewrite ty_fval_nocell in Hf; [|exact no_cell]. apply fmap_Some in Hf as [v [Hv _]]. by eexists.
  Qed.

  (** Below no shared reference (in [Owned] or [Uniq] mode, below any number of unique
      borrows): the access [vroot_bacc]; an unblocked leaf is owned (its bytes are their
      own guard), a shared-blocked leaf in [Owned] mode is read from its sharing. *)
  Lemma wp_vplace_racc_noshr {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt: lty 𝔅) (ty: type 𝔅) κs `{!Copy ty} x ζm D tid p v (G: iProp Σ) Φ :
    lty_rleaf lt ty κs → lty_compb lt = false → lty_no_res lt ∨ pctx_uend K = None →
    Timeless G → lazyE ⊆ E →
    eval_path p = Some v → lty_wf (pctx_plug K lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_rcont K lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    assert (NoCell 𝔅) by exact (copy_nocell ty).
    iIntros (Hl Hlb Hnr ? HE Hp Hwf) "#LFT #PROPH #UNIQ #Alv G £ #⧖ ⧗p Own HΦ". rewrite /vplace_rcont.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    iAssert (G &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (G &&{↑NllftG}&&> @[κs])%I as "#Hκs".
    { iApply (guards_transitive with "Alv"). iApply llftl_intersect_incl_r. }
    set y := pctx_get K x.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + (1 + 4 * (D + 1)))) with "£")
      as "[£a [£k [£1 £r]]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc K lt with "LFT PROPH UNIQ Hu G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (_ & _ & #Wf) & H & P & #UI & Cl)";
      [done|done|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    set lK := pctx_vloc K (lty_size lt) x.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iAssert (G' &&{↑NllftG}&&> @[pctx_lft K])%I as "#G'u".
    { iApply (guards_transitive with "G'G Hu"). }
    iAssert (G' &&{↑NllftG}&&> @[κs])%I as "#G'κs".
    { iApply (guards_transitive with "G'G Hκs"). }
    destruct (lty_rleaf_rsv_or lt ty κs y ζm (pctx_vpath K) Hl Hlb) as [[α ->]|Hr].
    { (* A reserved-blocked leaf, in either mode: read from its shared view at [κs]. *)
      set r := lty_rfn (RsvBlocked ty α κs) y ζm (pctx_vpath K).
      iApply wp_fupd. iApply (wp_wand with "[P G']").
      { iApply (wp_pctx_vbptrs E K (lty_size (RsvBlocked ty α κs)) G' x bss p True%I with "[G'] P"); [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
      iIntros (w) "(-> & _ & G' & P)".
      iEval (rewrite /pctx_vbcloser_gen) in "Cl".
      iAssert (hole_bown bkh false false false (RsvBlocked ty α κs) (pctx_kind K (Owned 0) x)
        (lty_pat (RsvBlocked ty α κs)) r tπh dh gh tid lK ∗
        shr_view κs ty y dh gh tid lK)%I with "[H]" as "[H #V0]".
      { rewrite /r /=. destruct (pctx_kind K (Owned 0) x); simpl.
        - iDestruct "H" as (bπ cur Htπ) "[B #RV]". iSplitL; [|iExact "RV"]. iExists bπ, cur. by iFrame "B RV".
        - iDestruct "H" as "[B #RV]". by iFrame "B RV". }
      iAssert (shr_view κs ty y dh D tid lK) as "#V".
      { iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|]. iExact "V0". }
      iDestruct (lc_weaken (((D + 1) + (D + 1)) + 2 * (D + 1)) with "£r") as "[£c £l]"; [lia|].
      iMod (shr_view_copy with "G'κs G' £c V") as (wv Hwv) "[#Gho G']"; [done..|].
      iDestruct "V" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
      iModIntro. iApply ("HΦ" $! lK G' (D + 1) dh D with "[%] [] G' £l Gho").
      { split_and!; [by eexists|lia|done]. }
      { iApply (bytes_grd_trans_r with "G'κs Pt"). }
      iIntros "G'".
      iMod ("Cl" $! (RsvBlocked ty α κs) r dh gh D [] 1%Qp True%I None tπh
        with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [] [] ⧖ G' P [] [H]") as "(Own & G & _)".
      { intros ??. by rewrite app_nil_r. }
      { done. }
      { done. }
      { lia. }
      { apply hole_ok_same. }
      { by iApply proph_obs_true. }
      { by iLeft. }
      { done. }
      { iIntros "_ !>". by iFrame "H". }
      iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p"). }
    rewrite Hr.
    (* The address of the hole. *)
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs E K (lty_size lt) G' x bss p True%I with "[G'] P"); [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - (* [Uniq] mode: the whole referent of the innermost unique borrow. *)
      iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
      destruct Hl as [|lt0 β ? ?|? ?| |? Hb];
        [|destruct (lty_compb_shrblk lt0 β Hlb) as [ty ->]|by destruct Hnr as [[]|?]; congruence|
        by simplify_eq/=|by rewrite Hb in Hlb]; last first.
      { (* A shared-blocked whole referent: its sharing guards its bytes. *)
        iEval (rewrite /=) in "H". iDestruct "H" as "[#[GPt Shr] Hole]".
        iAssert (shr_view β ty y dh D tid lK) as "#V".
        { iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|]. by iFrame "GPt Shr". }
        iDestruct (lc_weaken (((D + 1) + (D + 1)) + 2 * (D + 1)) with "£r") as "[£c £l]"; [lia|].
        iMod (shr_view_copy with "G'κs G' £c V") as (wv Hwv) "[#Gho G']"; [done..|].
        iDestruct "V" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
        iModIntro. iApply ("HΦ" $! lK G' (D + 1) dh D with "[%] [] G' £l Gho").
        { split_and!; [by eexists|lia|done]. }
        { iApply (bytes_grd_trans_r with "G'κs Pt"). }
        iIntros "G'".
        iMod ("Cl" $! (ShrBlocked (OfTy ty) β) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Hole]") as "(Own & G & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { done. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. rewrite /=. by iFrame "GPt Shr Hole". }
        iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p"). }
      iDestruct "H" as (? idx -> _) "Body".
      iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
        as (γ2) "[A [B [#Gh2 #Back2]]]"; [done|iApply guards_refl|].
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Aκ".
      { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
        by iApply pctx_lft_uend. }
      iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Aty".
      { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
        by iApply (pctx_lft_uincl_fold K _ (OfTy ty) with "UI"). }
      iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [done|].
      iMod (lc_fupd_elim_later with "£1 Pl") as "Pl".
      iMod (uniq_payload_run with "Aty B Pl") as "(B & #⧖' & #Gho1 & Pt1)"; [done|].
      iEval (rewrite rbytes_sized) in "Pt1".
      iDestruct (bytes_own_aligned with "Pt1") as %Hal.
      iDestruct (bytes_own_nocell_bytes with "Pt1") as (bs) "[Hbs %Hbs]".
      iDestruct (bytes_own_of_bytes with "Hbs") as "Pt1"; [done|done|].
      iDestruct (lc_weaken (2 * 0) with "£r") as "£0"; [lia|].
      iEval (rewrite /cbytes bytes_own_frz) in "Pt1". iDestruct "Pt1" as (fbs) "Pt1".
      iModIntro. iApply ("HΦ" $! lK (bytes_frz ty lK y fbs) 0 dh gh with "[%] [] Pt1 £0 Gho1").
      { split_and!; [by eapply ty_bytes_val|lia|lia]. }
      { iApply bytes_grd_refl. by rewrite ty_bsize_eq. }
      iIntros "Pt1". iDestruct (bytes_frz_own with "Pt1") as "Pt1".
      iSpecialize ("CloseB" $! y dh gh with "[%] [Pt1] ⧗1"); [apply syn_pmeta_eq_sized| |].
      { iNext. rewrite rbytes_sized. by iFrame "⧖' Gho1 Pt1". }
      iMod (fupd_mask_mono with "CloseB") as "[Body A]"; [done|].
      iMod (fupd_mask_mono with "(Back2 A B)") as "G'"; [done|].
      iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
        with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Body]") as "(Own & G & _)".
      { intros ??. apply prfn_rsv_in. }
      { solve_pmeta. }
      { apply lty_rok_in. }
      { lia. }
      { done. }
      { by iLeft. }
      { done. }
      { iIntros "_ !>". iSplit; [|done]. 
        iExists y, idx. iFrame. iPureIntro. split; [done|]. by rewrite syn_pmeta_sized. }
      iModIntro. iFrame "G". iApply (vplace_at_close with "⧖ ⧗p"); [done|]. by rewrite Hr.
    - (* [Owned] mode. *)
      iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
      iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
      have Hm := pctx_hmode_le K 0. set mh := pctx_hmode K 0.
      destruct Hl as [|lt0 β ? ?|? Hres| |? Hb];
        [|destruct (lty_compb_shrblk lt0 β Hlb) as [ty ->]| |by simplify_eq/=|by rewrite Hb in Hlb].
      + iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 #Gho1]".
        iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
        iMod (lc_fupd_elim_laterN with "£k Gho1") as "#Gho1'".
        iDestruct (lc_weaken (2 * 0) with "£r") as "£0"; [lia|].
        iDestruct (bkfrz_val with "Pt1") as %[wv Hwv].
        iModIntro. iApply ("HΦ" $! lK (bkfrz bkh ty lK y fbs) 0 dh gh with "[%] [] Pt1 £0 Gho1'").
        { split_and!; [by eexists|lia|lia]. }
        { iSplit; [by rewrite ty_bsize_eq|]. iExists fbs. rewrite bkfrz_b.
          iApply (guards_bytes_frz_b with "Wf"); [solve_ndisj|]. iApply guards_refl. }
        iIntros "Pt1".
        iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Pt1]") as "(Own & G & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { split; [apply hole_cond_same|apply hole_ucond_same]. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iExists bπ. iSplit; [done|]. iExists y, fbs.
          iSplit; [done|]. iSplit; [done|]. iFrame "Gho1 Pt1". }
        iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p").
      + (* A shared-blocked leaf: its sharing guards its bytes. *)
        iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs ->) "(%Hbπ & #Hpb & #GPt & #Shr & Inh)".
        iAssert (shr_view β ty y dh D tid lK) as "#V".
        { iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
          rewrite shr_view_sized. iFrame "Shr". iApply (bytes_xgrd_grd_mono with "GPt"); lia. }
        iDestruct (lc_weaken (((D + 1) + (D + 1)) + 2 * (D + 1)) with "£r") as "[£c £l]"; [lia|].
        iMod (shr_view_copy with "G'κs G' £c V") as (wv Hwv) "[#Gho G']"; [done..|].
        iDestruct "V" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
        iModIntro. iApply ("HΦ" $! lK G' (D + 1) dh D with "[%] [] G' £l Gho").
        { split_and!; [by eexists|lia|done]. }
        { iApply (bytes_grd_trans_r with "G'κs Pt"). }
        iIntros "G'".
        iMod ("Cl" $! (ShrBlocked (OfTy ty) β) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Inh]") as "(Own & G & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { split; [apply hole_cond_same|apply hole_ucond_same]. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iExists bπ. iSplit; [done|]. iExists y, fbs. by iFrame "GPt Shr Inh Hpb". }
        iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p").
      + (* A resolved leaf (in [Owned] mode): its resolved ownership is its ownership
           ([ResOwn]), persistent ([Copy]). *)
        have Hok : lty_hok K (OfRes ty) by apply lty_hok_hole_of_wf, (lty_wf_plug K _ Hwf).
        iEval (simpl) in "H". iDestruct "H" as (? fbs -> Htπ) "[Pt1 Gho1]".
        iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
        iMod (lc_fupd_elim_laterN with "£k Gho1") as (d' g' [Hd' Hg']) "Gho1".
        iEval (rewrite res_own) in "Gho1".
        iDestruct (ty_gho_own_depth_mono _ d' g' dh gh with "Gho1") as "[#Gho1' _]"; [lia|lia|].
        iDestruct (lc_weaken (2 * 0) with "£r") as "£0"; [lia|].
        iDestruct (bkfrz_val with "Pt1") as %[wv Hwv].
        iModIntro. iApply ("HΦ" $! lK (bkfrz bkh ty lK y fbs) 0 dh gh with "[%] [] Pt1 £0 Gho1'").
        { split_and!; [by eexists|lia|lia]. }
        { iSplit; [by rewrite ty_bsize_eq|]. iExists fbs. rewrite bkfrz_b.
          iApply (guards_bytes_frz_b with "Wf"); [solve_ndisj|]. iApply guards_refl. }
        iIntros "Pt1".
        iMod ("Cl" $! (OfRes ty) (inl (PlaceIn y)) dh gh D [] 1%Qp True%I None tπh
          with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [//] [//] [] ⧖ G' P [] [Pt1]") as "(Own & G & _)".
        { intros ??. apply prfn_rsv_in. }
        { solve_pmeta. }
        { apply lty_rok_in. }
        { lia. }
        { split; [apply hole_cond_same|apply hole_ucond_same]. }
        { by iLeft. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iExists y, fbs. iSplit; [done|]. iSplit; [done|]. iFrame "Pt1".
          iApply bi.laterN_intro. iExists dh, gh. iSplit; [done|]. by rewrite res_own. }
        iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p").
  Qed.

  (** Below a shared reference at the hole of [K1] (below a root owned pointer or unique
      borrow): phase 1 accesses the shared reference ([wp_pshr_open]), phase 2 pushes the
      shared view of its referent through [K2]; the leaf is shared. *)
  Lemma wp_vplace_racc_pshr {ℭ 𝔅 𝔄} E (K1: pctx (at_locₛ 𝔅) 𝔄) `{!PctxNoShr K1}
      `{!PctxVRoot K1} κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) κs
      `{!Copy ty} x ζm D tid p v (G: iProp Σ) Φ :
    let K := pctx_app K1 (PShr κ K2) in
    pctx_rleaf K lt ty κs → Timeless G → lazyE ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_rcont K lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    intros K [-> ->]%pctx_rleaf_app_shr ? HE Hp Hwf.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    rewrite /K /vplace_rcont pctx_plug_app pctx_vexpr_app // pctx_get_app pctx_vrfn_app_shr /pctx_expr.
    cbn [pctx_place]. rewrite pctx_expr_ptr_root.
    rewrite /K pctx_plug_app in Hwf.
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell _).
    iIntros "#LFT #PROPH #UNIQ #Alv G £ #⧖ ⧗p Own HΦ".
    iAssert (G &&{↑NllftG}&&>
      @[pctx_lft K1 ⊓ pctx_lft' K2 κ])%I as "#Hus".
    { iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      iApply pctx_lft_app_shr. exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf). }
    iAssert (G &&{↑NllftG}&&> @[pctx_lft K1])%I as "#Hu".
    { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_l. }
    iAssert (G &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Hus"). iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken (pshr_cred D + 4 * (D + 1)) with "£") as "[£a £r]";
      [apply pshr_cred_step|].
    iApply wp_fupd.
    iApply (wp_pshr_open _ K1 κ K2 lt (pctx_plug K2 lt) x ζm D tid _ p G
      with "LFT PROPH UNIQ Hu Hs G £a ⧖ [] Own"); [done|done|done|done|..].
    { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
    iIntros (dh Hdh (Hin1 & Hin2 & Hvin & _)) "G Own #V".
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell _).
    iEval (rewrite node_view_sized) in "V".
    iAssert (G &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). iApply pctx_lft'_slft. exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf). }
    iDestruct (lc_weaken (((D + 1) + (D + 1)) + 2 * (D + 1)) with "£r") as "[£c £l]"; [lia|].
    iMod (shr_view_copy with "Hsl G £c V") as (wv Hwv) "[#Gho G]"; [done..|].
    iDestruct "V" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
    iModIntro. iApply ("HΦ" $! _ G (D + 1) dh D with "[%] [] G £l Gho").
    { split_and!; [by eexists|lia|done]. }
    { iApply (bytes_grd_trans_r with "Hsl Pt"). }
    iIntros "G !>". iFrame "G".
    by iApply (vplace_at_close with "⧖ ⧗p Own").
  Qed.


  (** ** Reading in a view

      The read access to the hole of [K] in the view of a place at [l] (the referent of a
      resolved unique borrow, at [κ]): the access to a sub-place of the view
      ([view_pctx_acc]) down to the hole or to the first shared reference, whose shared view
      is then pushed through the rest of the context ([shr_pctx_view]). The base address [e]
      is evaluated first; [R] is what its evaluation keeps. The leaf is shared (a compound
      place from the views of its parts, [vcleaf_view_shared], at the valid location of the
      hole, [view_pctx_valid]): its bytes are guarded by [G], and the view is given back at
      once. *)
  Definition view_cred (M: nat) : nat := 6 * M * M + 14 * M + 6.

  Lemma wp_view_racc {ℭ 𝔅} E (K: pctx ℭ 𝔅) `{!pctx_read K} `{!PctxSized K} κ (lt: lty ℭ) (ty: type ℭ) κs
      `{!Copy ty} m z ζm q d g tid (l: loc) M (G R: iProp Σ) (e: expr) (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E → pctx_mok K false → Timeless G → pctx_rleaf K lt ty κs → lty_not_rsv lt → d ≤ M → g ≤ M →
    ptr_valid_range l (syn_vbsize z) →
    let V := lty_view (pctx_plug K lt) κ m (pctx_pat K (lty_pat lt))
      (pctx_rfn K z ζm q (lty_rfn lt (pctx_get K z) ζm (pctx_path K q))) d g tid l in
    (G &&{↑NllftG}&&> @[pctx_lft' K κ ⊓ κs]) -∗ G -∗ £(view_cred M) -∗ V -∗
    WP e @ E {{ v, ⌜v = #(l)⌝ ∗ R }} -∗
    (∀ (l': loc) dd dh gh, ⌜is_Some (ty.(ty_val) (pctx_get K z)) ∧ dh ≤ M ∧ gh ≤ M⌝ -∗
      bytes_grd G (↑naN) dd ty l' (pctx_get K z) -∗ £(2 * dd) -∗
      ty.(ty_gho_own) (pctx_get K z) dh gh tid -∗ R -∗ G -∗ V -∗ Φ #l') -∗
    WP pctx_expr K e @ E {{ Φ }}.
  Proof.
    intros HE Hmk ? Hl Hnrsv Hd Hg Hvz V. iIntros "#Gs G £ V WPe HΦ".
    iAssert (G &&{↑NllftG}&&> @[pctx_lft' K κ])%I as "#Gs1".
    { iApply (guards_transitive with "Gs"). iApply llftl_intersect_incl_l. }
    iApply wp_fupd.
    destruct (pctx_read_split K ltac:(assumption))
      as [(HK & Hsw & Htm)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm)|
        (𝔅' & κ' & K1 & K2 & -> & HK1 & Hsw & Htm & _)]].
    - (* Below no shared reference: the leaf is shared in the view. *)
      have ? : PctxNoShr K := HK. have ? : PctxSwf K := conj Hsw Htm.
      have Hl' := pctx_rleaf_noshr K lt ty κs HK Hl.
      have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell ty).
      iDestruct (view_pctx_no_opened K κ lt with "V") as "[V %Hno]"; [solve_lshape|].
      iDestruct (view_pctx_valid K κ lt m (lty_pat lt) _ z ζm q d g tid l with "V")
        as "[V %Hval]"; [apply sized|solve_lshape|done|].
      iDestruct (view_pctx_acc K κ lt m (lty_pat lt) _ z ζm q d g tid l G with "Gs1 V")
        as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|..].
      set rh := lty_rfn lt (pctx_get K z) ζm (pctx_path K q).
      iAssert (lty_view lt (pctx_slft K κ) (pctx_hmode K m) (lty_pat lt) rh dh gh tid
          (pctx_loc K (lty_size lt) z l) ∗
        □ shr_view (pctx_slft K κ ⊓ κs) ty (pctx_get K z) dh gh tid (pctx_loc K (lty_size lt) z l))%I
        with "[Vh]" as "[Vh #Vs]".
      { destruct (lty_compb lt) eqn:Hc.
        - destruct (lty_rleaf_comp_inv _ _ _ Hl' _ Hc) as (-> & -> & Hcr).
          iApply (vcleaf_view_shared with "Vh"); [by apply lty_crleaf_vcleaf|].
          rewrite /lty_size. by apply Hval.
        - have Hn : lty_no_reserved lt.
          { move: Hnrsv. rewrite /lty_not_rsv /lty_no_reserved Hc. by destruct lt. }
          rewrite /rh (lty_rleaf_rfn _ _ _ _ _ _ Hl' Hn).
          by iApply (lty_rleaf_shared with "Vh"). }
      iDestruct (shr_view_depth_mono _ _ _ dh gh dh M with "Vs") as "#Vs'"; [lia|lia|].
      iAssert (G &&{↑NllftG}&&> @[pctx_slft K κ ⊓ κs])%I as "#Gsl".
      { iApply (guards_transitive with "Gs"). iApply llftl_incl_glb;
          [|iApply llftl_intersect_incl_r].
        iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|by iApply pctx_lft'_slft]. }
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K + (((M + 1) + (M + 1)) + 2 * (M + 1)))
        with "£") as "(£s & £c & £l)"; [rewrite /view_cred; nia|].
      iApply (wp_pctx_sexpr E K (lty_size lt) (g + 1) G z l e); [done|by apply pctx_mokb_flag|].
      iApply (wp_wand with "WPe"). iIntros (v) "[-> R]".
      iFrame "Gp £s G". iSplit; [done|]. iIntros "G".
      iMod (shr_view_copy with "Gsl G £c Vs'") as (w Hw) "[#Gho G]"; [done..|].
      iDestruct "Vs'" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
      iModIntro. iApply ("HΦ" with "[%] [] £l Gho R G"); [split_and!; [by eexists|lia|lia]| |].
      { iApply (bytes_grd_trans_r with "Gsl Pt"). }
      iApply ("Cl" $! lt (lty_pat lt) rh dh gh d g
        with "[//] [//] [%] [//] [//] [%] [%] [Vh]"); [by right|lia|right; apply hole_vsame_refl|iExact "Vh"].
    - (* Below a shared reference at the hole of [K1] in the view. *)
      have ? : PctxNoShr K1 := HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      apply pctx_rleaf_app_shr in Hl as [-> ->].
      rewrite /V pctx_plug_app pctx_pat_app pctx_rfn_app pctx_get_app pctx_path_app_ctx
        pctx_expr_app // pctx_lft'_app //.
      cbn [pctx_plug pctx_pat pctx_rfn pctx_get pctx_lft'].
      iDestruct (view_pctx_shr_no_opened with "V") as "[V [%Hno1 %Hno2]]".
      rewrite (pctx_lft'_slft_noshr K1) //.
      iDestruct (view_pctx_acc K1 κ (ShrLty (pctx_plug K2 lt) κ') m PatLeaf
        (inl (PlaceIn (pctx_get K1 z))) z ζm q d g tid l G with "[] V")
        as (dh gh) "([%Hdh [%Hgh %Hin]] & Vh & #Gp & [Cl _])"; [solve_lshape|..].
      { iApply (guards_transitive with "Gs1"). rewrite (pctx_lft'_slft_noshr K1) //.
        iApply llftl_incl_trans; [by iApply pctx_lft'_incl|]. iApply llftl_intersect_incl_l. }
      set y := pctx_get K1 z. set κh := pctx_slft K1 κ.
      set lh := pctx_loc K1 (lty_size (ShrLty (pctx_plug K2 lt) κ')) z l.
      iDestruct "Vh" as "[Vl %Hvin]". iEval (rewrite /= /view_leaf) in "Vl".
      iDestruct "Vl" as (? ->) "#(Gb & Shr)".
      simpl in Hvin. have Hvin0 := Hvin. apply lty_vin_plug in Hvin as (Hvin2 & _ & Hfe).
      have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell _).
      iDestruct (lc_weaken (2 * (g + 1) * pctx_dlev K1 + (dh * (gh + 3) +
        (2 * (g + 1) * (M + 1) + (((M + 1) + (M + 1)) + 2 * (M + 1))))) with "£")
        as "(£s & £v & £s2 & £c & £l)".
      { rewrite /view_cred. nia. }
      iMod (shr_pctx_view (PShr κ' K2) κh lt y dh gh tid lh G with "[] £v []")
        as "[#Gp2 (%dh' & %Hdh' & #Vh2)]".
      { done. }
      { done. }
      { rename select (PctxSized _) into HS. by apply pctx_sized_app in HS as [_ ?]. }
      { iApply (guards_transitive with "Gs"). iApply llftl_intersect_incl_l. }
      { rewrite /node_view /= /shr_view. by iFrame "Gb Shr". }
      iEval (rewrite node_view_sized) in "Vh2".
      iAssert (G &&{↑NllftG}&&> @[pctx_slft K2 κ'])%I as "#Gsl".
      { iApply (guards_transitive with "Gs"). iApply llftl_incl_trans;
          [iApply llftl_intersect_incl_l|].
        iApply llftl_incl_trans; [|by iApply pctx_lft'_slft].
        iApply pctx_lft'_mono. unfold meet, llft_intersect. set_solver. }
      iDestruct (shr_view_depth_mono _ _ _ dh' gh dh' M with "Vh2") as "#Vh2'"; [lia|lia|].
      iApply (wp_pctx_sexpr E (PShr κ' K2) (lty_size lt) (gh + 1) G y lh (pctx_expr K1 e));
        [done|exact (pctx_mokb_flag _ _ _ (pctx_mok_app_r _ _ _ _ Hmk))|].
      iApply (wp_pctx_sexpr E K1 (lty_size (ShrLty (pctx_plug K2 lt) κ')) (g + 1) G z l e);
        [done|exact (pctx_mok_app_l _ _ _ _ Hmk)|].
      iApply (wp_wand with "WPe"). iIntros (v) "[-> R]".
      iSplit; [done|]. iSplitR; [iExact "Gp"|]. iSplitL "£s"; [iExact "£s"|].
      iSplitL "G"; [iExact "G"|]. iIntros "G".
      iSplit; [done|]. iSplitR; [iExact "Gp2"|].
      iSplitL "£s2"; [iApply (lc_weaken with "£s2"); simpl in *; nia|].
      iSplitL "G"; [iExact "G"|]. iIntros "G".
      iMod (shr_view_copy with "Gsl G £c Vh2'") as (w Hw) "[#Gho G]"; [done..|].
      iDestruct "Vh2'" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
      iModIntro. iApply ("HΦ" with "[%] [] £l Gho R G");
        [split_and!; [by eexists|simpl in *; lia..]| |].
      { iApply (bytes_grd_trans_r with "Gsl Pt"). }
      iApply ("Cl" $! (ShrLty (pctx_plug K2 lt) κ') PatLeaf (inl (PlaceIn y)) dh gh d g
        with "[//] [//] [%] [//] [//] [%] [%] []"); [by right|lia|right; apply hole_vsame_refl|].
      rewrite /=. iSplit; [|done]. rewrite /view_leaf. iExists y. by iFrame "Gb Shr".
    - (* A resolved unique borrow in a view: its view is empty. *)
      have ? : PctxNoShr K1 := pctx_owned_noshr K1 HK1. have ? : PctxSwf K1 := conj Hsw Htm.
      rewrite /V pctx_plug_app pctx_pat_app pctx_rfn_app.
      iDestruct (view_pctx_acc K1 κ (ResUniqLty (pctx_plug K2 lt) κ') m _ _ _ _ _ _ _ _ _ _ with "[] V")
        as (dh gh) "(_ & [] & _)"; [solve_lshape|..].
      iApply guards_refl.
  Qed.

  (** Below a resolved unique borrow at the hole of [K1] (in the owned part of a place rooted
      at an owned location): the pointer of the resolved borrow is loaded, and the hole is
      read in the view of its referent. *)
  Lemma wp_vplace_racc_res {ℭ 𝔅 𝔄} E n (K1: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxOwnedPath K1}
      κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) κs `{!Copy ty} x ζm D tid p v
      (G: iProp Σ) Φ :
    let K := POwn n (pctx_app K1 (PResUniq κ K2)) in
    pctx_rleaf K lt ty κs → Timeless G → ↑NllftG ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) →
    (G &&{↑NllftG}&&> @[pctx_lft K ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_rcont K lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    intros K Hl ? HE Hp Hwf.
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell ty).
    have [? [??]] : Sized 𝔅 ∧ pctx_sized K2 ∧ pctx_read K2.
    { rewrite /K /= pctx_plug_app in Hwf. exact (pctx_res_view_of_wf (POwn n K1) κ K2 lt Hwf). }
    have ? : PctxSized K2 by done. have ? : pctx_read K2 by done.
    have HKs1 : PctxNoShr K1 by apply pctx_owned_noshr.
    have Hl' := pctx_rleaf_app_noshr K1 _ lt ty κs HKs1 Hl.
    iIntros "#Alv G £ #⧖ ⧗p Own HΦ".
    destruct x as [[l bs0] x₀].
    rewrite /K /vplace_rcont (pctx_vexpr_app (POwn n K1) (PResUniq κ K2)) // pctx_expr_res;
      [|by apply pctx_mflag_sized]. rewrite /= pctx_plug_app pctx_rfn_app pctx_get_app
      pctx_path_app_ctx ptr_load_expr_sized; [|exact sized].
    rewrite /K /= pctx_plug_app in Hwf.
    have ? : PctxSwf K1 by apply (pctx_swf_of_wf_ns (POwn n K1) (ResUniqLty (pctx_plug K2 lt) κ) (λ H, H) Hwf).
    iDestruct "Own" as (d g -> Hvr Hle) "[Fr Own]".
    have HKw : pctx_swf K1 by apply pctx_swf_c.
    rewrite (oroot_ok_pmeta l x₀) in Hvr; [|apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]].
    iEval (rewrite (oroot_fr_pmeta n x₀); [|apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]]) in "Fr".
    iAssert (G &&{↑NllftG}&&> @[pctx_lft' K2 κ ⊓ κs])%I as "#Hs".
    { iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      iApply pctx_lft_app_res. }
    set lt1 := ResUniqLty (pctx_plug K2 lt) κ.
    iDestruct (vroot_bown_gplug_open with "Own") as (tπh bkh) "(H & Rest & _)";
      [solve_lshape|by rewrite prfn_pmeta_sized; [|exact sized]; rewrite syn_pmeta_sized; [|exact sized]|by destruct Hvr|].
    iDestruct (vroot_bframe_mode_le with "Rest") as %Hk.
    iDestruct (bi.persistent_entails_r _ _ (vroot_bframe_hole_bk _ _ _ _ _ _ _ _ _ _ _ _ _ _) with "Rest")
      as "[Rest [_ #Wf]]".
    set y := pctx_get K1 x₀.
    set q0 := pctx_path K1 [].
    set lK := pctx_loc K1 (lty_size lt1) x₀ l.
    destruct y as [[[[[ly z] ξi] d0] g0] idx0] eqn:Hy.
    rewrite /= /res_bnodeb /=. iDestruct "H" as "(Pt & %Hvn & N)".
    iEval (rewrite prfn_pmeta_sized; [|exact sized]) in "Pt".
    iDestruct (lc_weaken (pctx_mode K1 1 + view_cred D) with "£") as "[£m £]";
      [rewrite /advance_credits /view_cred pctx_mode_add; nia|].
    iMod (lc_fupd_elim_laterN with "£m N") as "(#Incl & #Up & %d' & %g' & %Hle' & V)".
    rewrite lty_pat_plug.
    have ?: pctx_depth K1 d ≤ d by (rewrite pctx_depth_sub; lia).
    iApply (wp_view_racc _ K2 κ lt ty κs 0 z ζm (false :: q0) d' g' tid ly D G
      (ptr_bcellb bkh lK ly PMThin tπh ∗
        vroot_bframe K1 (lty_size lt1) _ x₀ ζm _ tπh _ bkh bs0 d g tid l)%I
      with "Hs G £ V [Pt Rest]"); [done|by eapply (pctx_mok_res_of_wf (POwn n K1))|by destruct Hl'|by destruct Hl'|lia|lia| |..].
    { rewrite syn_vbsize_sized; [|exact sized]. by rewrite ty_vvalid_sized_syn in Hvn. }
    { wp_bind (pctx_vexpr _ _). rewrite /pctx_vexpr; cbn [pctx_place].
      iApply (wp_wand with "[Rest]").
      { iApply (wp_vroot_bframe_ptr _ K1 (lty_size lt1) _ x₀ ζm _ tπh _ bkh bs0 d g tid l _ True True with "[] Rest");
          [done|exact (pctx_mok_of_wf (POwn n K1) _ false Hwf)|by eapply oroot_ok_pm_valid|].
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
        rewrite (pctx_rfn_pmeta_sized K1); [by iFrame|first [done|solve_tpmok]..]. }
      iIntros (w) "(-> & _ & _ & Rest)".
      wp_bind (Load _ _ _). iApply (wp_wand with "[Pt]").
      { iApply (wp_ptr_bcellb_load _ _ MKThin with "Wf Pt"); done. }
      iIntros (w) "[-> Pt]". iSplit; [done|]. iFrame. }
    iIntros (l' dd dh gh (Hw & ? & ?)) "#Guard £dd #Gho [Pt Rest] G V".
    iApply ("HΦ" $! l' G dd dh gh with "[%] Guard G £dd Gho"); [done|].
    iIntros "G !>". iFrame "G".
    iApply (vplace_at_close (POwn n K1) _ _ _ D with "⧖ ⧗p"); [done|].
    rewrite (pctx_rfn_pmeta_sized K1) //; [|solve_tpmok].
    iApply (vroot_own_own_intro n (pctx_plug K1 lt1) l bs0
      (pctx_rfn K1 x₀ ζm [] (lty_rfn lt1 (pctx_get K1 x₀) ζm (pctx_path K1 []))) x₀ D d g
      with "[//] Fr");
      [apply (pctx_rfn_pmeta_sized K1); first [done|solve_tpmok]|lia|lia|].
    rewrite -/y Hy /= lty_rfn_plug. iApply (vroot_bown_gplug_close with "[Pt V] Rest"); [solve_lshape|..].
    rewrite /= /res_bnodeb /= prfn_pmeta_sized; [|exact sized]. iFrame "Pt". iSplit; [iPureIntro; erewrite ty_vvalid_pmeta; [exact Hvn|]; by apply syn_pmeta_eq_sized|].
    iApply bi.laterN_intro. iFrame "Incl". iSplitR; [by rewrite ?lty_rfn_plug|].
    iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug.
  Qed.

  (** Below the resolved unique borrow at the root ([p ◁ₗ ResUniqLty (K2[lt]) κ]). *)
  Lemma wp_vplace_racc_res_root {ℭ 𝔅} E κ (K2: pctx ℭ 𝔅) (lt: lty ℭ)
      (ty: type ℭ) κs `{!Copy ty} x ζm D tid p v (G: iProp Σ) Φ :
    pctx_rleaf (PResUniq κ K2) lt ty κs → Timeless G → ↑NllftG ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug (PResUniq κ K2) lt) →
    (G &&{↑NllftG}&&> @[pctx_lft (PResUniq κ K2) ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug (PResUniq κ K2) lt)) -∗
    vroot_own (pctx_plug (PResUniq κ K2) lt)
      (pctx_vrfn (PResUniq κ K2) x ζm
        (lty_rfn lt (pctx_get (PResUniq κ K2) x) ζm (pctx_vpath (PResUniq κ K2)))) D tid v -∗
    vplace_rcont (PResUniq κ K2) lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr (PResUniq κ K2) p @ E {{ Φ }}.
  Proof.
    iIntros (Hl ? HE Hp Hwf) "#Alv G £ #⧖ ⧗p Own HΦ". rewrite /vplace_rcont /=.
    iEval (rewrite pctx_lft_res) in "Alv".
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell ty).
    destruct (pctx_res_view_of_wf PHole κ K2 lt Hwf) as (Hs𝔅 & ? & ?).
    rewrite pctx_vexpr_res_sized; [|exact Hs𝔅|exact (pctx_mflag_sized K2 Hs𝔅)].
    have ? : PctxSized K2 by done. have ? : pctx_read K2 by done.
    destruct x as [[[[[lx z] ξi] d0] g0] idx0].
    iDestruct "Own" as (d g [Hd Hg]) "[-> (%Hvrr & #Incl & #Up & %d' & %g' & %Hle' & V)]".
    rewrite lty_pat_plug.
    iDestruct (lc_weaken (view_cred D) with "£") as "£";
      [rewrite /advance_credits /view_cred; nia|].
    iApply (wp_view_racc _ K2 κ lt ty κs 0 z ζm [] d' g' tid lx D G
      True%I with "Alv G £ V [] [-]"); [done|by eapply (pctx_mok_res_of_wf PHole)|by destruct Hl|by destruct Hl|lia|lia| |..].
    { have ? : Sized 𝔅 by exact Hs𝔅. rewrite syn_vbsize_sized; [|exact Hs𝔅].
      by rewrite ty_vvalid_sized_syn in Hvrr. }
    { wp_bind p. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". iFrame; by iPureIntro. }
    iIntros (l' dd dh gh (Hw & ? & ?)) "#Guard £dd #Gho _ G V".
    iApply ("HΦ" $! l' G dd dh gh with "[%] Guard G £dd Gho"); [done|].
    iIntros "G !>". iFrame "G".
    iApply (vplace_at_close (PResUniq κ K2) _ _ _ D with "⧖ ⧗p"); [done|]. rewrite /=.
    iExists d, g. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame "Incl Up".
    iExists d', g'. iSplit; [done|]. by rewrite lty_pat_plug.
  Qed.

  (** The read access to the shared reference at the root ([p ◁ₗ ShrLty (K2[lt]) κ]), whose
      address is the value of [ea]. *)
  Lemma wp_vplace_racc_pshr_root_at {ℭ 𝔅} E κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) κs
      `{!Copy ty} x ζm D tid k ea (c: bool) v (G: iProp Σ) Φ :
    pctx_rleaf (PShr κ K2) lt ty κs → Timeless G → ↑NllftG ⊆ E →
    lty_wf (pctx_plug (PShr κ K2) lt) → (c → pctx_fat K2 true = false) → pctx_mok K2 c →
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ WP ea @ E {{ w, ∃ pm,
      ⌜w = MLitV (ptr_value x.1 pm) ∧ pm_kind pm = k ∧ (c → pm = syn_pmeta x.2)⌝ }}) -∗
    (G &&{↑NllftG}&&> @[pctx_lft (PShr κ K2) ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
    vroot_own (pctx_plug (PShr κ K2) lt)
      (pctx_vrfn (PShr κ K2) x ζm
        (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2)))) D tid v -∗
    vplace_rcont (PShr κ K2) lt ty x ζm D tid v E G Φ -∗
    WP pe_addr (pctx_place K2 (PEDeref k (PELocal ea))) @ E {{ Φ }}.
  Proof.
    intros [-> ->] ? HE Hwf Hcf Hm. iIntros "WPa #Alv G £ #⧖ ⧗p Own HΦ". rewrite /vplace_rcont /=.
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell _).
    have ? : PctxSized K2 by apply (pctx_sized_shr_of_wf PHole κ K2 lt Hwf).
    iAssert (G &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Alv"). rewrite -(pctx_lft_shr K2 κ). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pshr_cred D + 4 * (D + 1)) with "£") as "[£a £r]";
      [apply pshr_cred_step|].
    iApply wp_fupd.
    iApply (wp_pshr_open_root_gen _ κ K2 lt (pctx_plug K2 lt) x D tid v k ea c G
      with "Hs G £a WPa Own"); [done..|].
    iIntros (dh Hdh (Hin2 & Hvin & _)) "G Own #V".
    have ? : Sized ℭ by apply nocell_sized; exact (copy_nocell _).
    iEval (rewrite node_view_sized) in "V".
    iAssert (G &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). iApply pctx_lft'_slft. exact (pctx_no_opened_shr_of_wf PHole κ K2 lt Hwf). }
    iDestruct (lc_weaken (((D + 1) + (D + 1)) + 2 * (D + 1)) with "£r") as "[£c £l]"; [lia|].
    iMod (shr_view_copy with "Hsl G £c V") as (wv Hwv) "[#Gho G]"; [done..|].
    iDestruct "V" as "(Pt & _)". iEval (rewrite vbytes_grd_sized) in "Pt".
    iModIntro. iApply ("HΦ" $! _ G (D + 1) dh D with "[%] [] G £l Gho").
    { split_and!; [by eexists|lia|done]. }
    { iApply (bytes_grd_trans_r with "Hsl Pt"). }
    iIntros "G !>". iFrame "G".
    by iApply (vplace_at_close (PShr κ K2) _ _ _ D with "⧖ ⧗p Own").
  Qed.

  (** The read access to the shared reference at the root ([p ◁ₗ ShrLty (K2[lt]) κ]). *)
  Lemma wp_vplace_racc_pshr_root {ℭ 𝔅} E κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) (ty: type ℭ) κs
      `{!Copy ty} x ζm D tid p v (G: iProp Σ) Φ :
    pctx_rleaf (PShr κ K2) lt ty κs → Timeless G → ↑NllftG ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug (PShr κ K2) lt) →
    (G &&{↑NllftG}&&> @[pctx_lft (PShr κ K2) ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug (PShr κ K2) lt)) -∗
    vroot_own (pctx_plug (PShr κ K2) lt)
      (pctx_vrfn (PShr κ K2) x ζm
        (lty_rfn lt (pctx_get (PShr κ K2) x) ζm (pctx_vpath (PShr κ K2)))) D tid v -∗
    vplace_rcont (PShr κ K2) lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr (PShr κ K2) p @ E {{ Φ }}.
  Proof.
    intros Hl ? HE Hp Hwf. iIntros "Alv G £ ⧖ ⧗p Own HΦ".
    iApply (wp_vplace_racc_pshr_root_at _ κ K2 lt ty κs x ζm D tid _ p (negb (pctx_fat K2 true))
      with "[] Alv G £ ⧖ ⧗p Own HΦ");
      [done|done|done|by destruct (pctx_fat K2 true)|apply pctx_mok_nfat; by eapply (pctx_mok_shr_of_wf PHole)|].
    iIntros (->). iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    iExists (syn_pmeta x.2). iPureIntro. split_and!; [done|apply syn_kind_pmeta|done].
  Qed.

  (** ** The read access

      The read access to the hole of [K], for any [K] of the read rule, at the address of
      the hole ([pctx_vexpr K p]), with the credits of a program step at the depth of the
      place. The context is split at its first shared reference or resolved unique borrow
      ([pctx_read_split]). *)
  (** A compound place below no shared reference, in [Owned] mode or at the whole referent of
      a unique borrow (its body, [vroot_bacc_cpd]): the guard [G2] is the guard of the access
      and the owned bytes of the place ([crleaf_bown_read]); the ghost ownership and the
      value come from one opening of a guard each. *)
  Lemma wp_vplace_racc_noshr_comp {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) `{!Copy (lty_fold lt)} x ζm D tid p v (G: iProp Σ) Φ :
    lty_crleaf 𝔅 lt → lty_compb lt = true → Timeless G → lazyE ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K ⊓ lty_rlft lt]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_rcont K lt (lty_fold lt) x ζm D tid v E G Φ -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    iIntros (Hl Hcb ? HE Hp Hwf) "#LFT #PROPH #UNIQ #Alv G £ #⧖ ⧗p Own HΦ". rewrite /vplace_rcont.
    have Hc : lty_is_cpd lt by destruct lt; try discriminate Hcb; simpl in Hcb |- *; try done; by destruct (lty_ofty _).
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    iAssert (G &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (G &&{↑NllftG}&&> @[lty_rlft lt])%I as "#Hκs".
    { iApply (guards_transitive with "Alv"). iApply llftl_intersect_incl_r. }
    set y := pctx_get K x.
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + ((D + 1 + D) + ((D + 1) + 2 * (D + 1)))) with "£")
      as "[£a [£g [£b £l]]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd K lt with "LFT PROPH UNIQ Hu G £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & #Wf & H & P & #UI & Cl)"; [done|done|done|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    set lK := pctx_vloc K (lty_size lt) x.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iAssert (G' &&{↑NllftG}&&> @[lty_rlft lt])%I as "#G'κs".
    { iApply (guards_transitive with "G'G Hκs"). }
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs E K (lty_size lt) G' x bss p True%I with "[G'] P"); [etrans; [|exact HE]; apply lazyE_NllftG|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    have Hm := pctx_cmode_le K x. set mh := pctx_cmode K x.
    iDestruct (crleaf_bown_read with "Wf H") as (R ?) "(R & ClR & #GR)";
      [done|done|by rewrite /lty_size in HlK|].
    iDestruct ("GR" $! (G' ∗ R)%I with "[] []") as "[#Pt #Gho]".
    { iApply (guards_transitive with "[] G'κs"). iApply guards_weaken_sep_l. }
    { iApply guards_weaken_sep_r. }
    (* The ghost ownership. *)
    iMod (guards_open_later with "Gho [$G' $R]") as "Op"; [solve_ndisj|].
    iDestruct (lc_weaken (gh + 1 + mh) with "£g") as "£g"; [lia|].
    iMod (lc_fupd_elim_laterN with "£g Op") as ">[#Gho1 Back]".
    iMod ("Back" with "Gho1") as "[G' R]".
    (* The value. *)
    iDestruct "Pt" as (Hvr fbs) "#GPt".
    iMod (guards_open_later with "GPt [$G' $R]") as "Op"; [solve_ndisj|].
    iDestruct (lc_weaken (gh + 1) with "£b") as "£b"; [lia|].
    iMod (lc_fupd_elim_laterN with "£b Op") as ">[Pt1 Back]".
    iDestruct (bytes_frz_val with "Pt1") as %[wv Hwv].
    iMod ("Back" with "Pt1") as "G2".
    iModIntro. iApply ("HΦ" $! lK (G' ∗ R)%I (D + 1) dh D with "[%] [] G2 £l [Gho1]").
    { split_and!; [by eexists|lia|done]. }
    { iSplit; [done|]. iExists fbs. iApply (lguards_weaken_later with "GPt"). lia. }
    { iDestruct (ty_gho_own_depth_mono _ dh gh dh D with "Gho1") as "[$ _]"; lia. }
    iIntros "[G' R]". iDestruct ("ClR" with "R") as "H".
    iMod ("Cl" $! lt (lty_rfn lt y ζm (pctx_vpath K)) dh gh D tπh
      with "[%] [//] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P H") as "(Own & G)".
    { apply lty_hok_hole_of_wf; [done|]. by apply lty_wf_plug. }
    { by intros. }
    { apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { by iLeft. }
    iModIntro. iFrame "G". by iApply (vplace_at_close with "⧖ ⧗p").
  Qed.

  Lemma wp_vplace_racc {𝔅 𝔄} E (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      (lt: lty 𝔅) (ty: type 𝔅) κs `{!Copy ty} x ζm D tid p v (G: iProp Σ) Φ :
    pctx_rleaf K lt ty κs → Timeless G → lazyE ⊆ E → eval_path p = Some v →
    lty_wf (pctx_plug K lt) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K ⊓ κs]) -∗ G -∗
    £(advance_credits D) -∗ ⧖D -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)))
      D tid v -∗
    vplace_rcont K lt ty x ζm D tid v E G Φ -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    intros Hl ? HE Hp Hwf. have ?: Sized 𝔅 by apply nocell_sized; exact (copy_nocell ty).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have HK : pctx_read K by apply (pctx_read_of_wf K lt Hwf).
    rename select (PctxVRoot K) into HR.
    destruct K as [| |? ? n K| |? ? κ K|? ? κ K|? ? κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka]; try done; simpl in HK.
    - destruct (pctx_read_split K HK) as [(HK' & _ & _)|[(𝔅' & κ & K1 & K2 & -> & HK1 & _ & _)|
        (𝔅' & κ & K1 & K2 & -> & HK1 & _ & _ & _)]].
      + have ?: PctxNoShr (POwn n K) := HK'.
        have Hl' := pctx_rleaf_noshr (POwn n K) lt ty κs HK' Hl.
        destruct (lty_compb lt) eqn:Hsb.
        { destruct (lty_rleaf_comp_inv _ _ _ Hl' _ Hsb) as (-> & -> & Hc).
          by apply (wp_vplace_racc_noshr_comp E (POwn n K) lt). }
        destruct (lty_rleaf_cases _ _ _ Hl') as [Hnr|(-> & Hres & ->)].
        * apply (wp_vplace_racc_noshr E (POwn n K) lt ty κs); try done. by left.
        * apply (wp_vplace_racc_noshr E (POwn n K) (OfRes ty) ty static); try done.
          right. by apply (pctx_uend_dead (POwn n K) _ ty (or_intror eq_refl)).
      + have ?: PctxNoShr (POwn n K1) := HK1.
        by apply (wp_vplace_racc_pshr E (POwn n K1) κ K2 lt ty κs).
      + have ?: PctxOwnedPath K1 := HK1.
        iIntros "_ _ _ Alv G £ ⧖ ⧗p Own HΦ".
        by iApply (wp_vplace_racc_res E n K1 κ K2 lt ty κs with "Alv G £ ⧖ ⧗p Own HΦ").
    - destruct HK as [HKs HK].
      destruct (pctx_read_split K HK) as [(HK' & _ & _)|[(𝔅' & κ' & K1 & K2 & -> & HK1 & _ & _)|
        (𝔅' & κ' & K1 & K2 & -> & HK1 & _)]].
      + have ?: PctxNoShr (PUniq κ K) := HK'.
        have Hl' := pctx_rleaf_noshr (PUniq κ K) lt ty κs HK' Hl.
        destruct (lty_compb lt) eqn:Hsb.
        { destruct (lty_rleaf_comp_inv _ _ _ Hl' _ Hsb) as (-> & -> & Hc).
          by apply (wp_vplace_racc_noshr_comp E (PUniq κ K) lt). }
        apply (wp_vplace_racc_noshr E (PUniq κ K) lt ty κs); [done|done| |done..].
        destruct Hl' as [|? ? ? ?|ty' ?| |? Hb]; [by left|by left| |by left|by rewrite Hb in Hsb].
        right. by apply (pctx_uend_dead (PUniq κ K) _ ty' (or_intror eq_refl)).
      + have ?: PctxNoShr (PUniq κ K1) := HK1.
        by apply (wp_vplace_racc_pshr E (PUniq κ K1) κ' K2 lt ty κs).
      + exfalso. apply (pctx_no_res_app_res K1 κ' K2); [by apply pctx_owned_noshr|done].
    - iIntros "_ _ _ Alv G £ ⧖ ⧗p Own HΦ".
      by iApply (wp_vplace_racc_pshr_root E κ K lt ty κs with "Alv G £ ⧖ ⧗p Own HΦ").
    - iIntros "_ _ _ Alv G £ ⧖ ⧗p Own HΦ".
      by iApply (wp_vplace_racc_res_root E κ K lt ty κs with "Alv G £ ⧖ ⧗p Own HΦ").
  Qed.
End read_acc.

(** * The rule *)

Section read.
  Context `{!typeG Σ}.

  (** Copying the value of a [Copy] leaf (of any size) out of the hole of [K], in any place
      rooted at a value: a typed [Load] ([!ᶜ{ty_mty ty}]) at the address of the hole, from
      the guarded bytes of the read access ([wp_load_na_guarded_gen]). The place does not
      change. *)
  (** The read at the depth [D] of the place, its credits from a package. *)
  Lemma wp_read_place {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} (lt: lty 𝔅) (ty: type 𝔅) κs
      tid x₀ ζm D v :
    pctx_rleaf K lt ty κs → Copy ty → lctx_lft_alive E L (pctx_lft K ⊓ κs) →
    eval_path p = Some v →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ ⧗(S (S D)) -∗ vplace_at (pctx_plug K lt) (x₀, ζm) D tid v -∗
    WP (!ᶜ{(ty_mty ty)} (pctx_vexpr K p))%E @ ⊤ ∖ ↑advN {{ λ w: val, llctx_interp L ∗
      tctx_elt_interp tid (w ◁ᵥ ty) (pctx_get K x₀) ∗ vplace_at (pctx_plug K lt) (x₀, ζm) D tid v }}.
  Proof.
    intros Hl Hcopy0 Alv Hp. assert (NoCell 𝔅) by exact (copy_nocell ty).
    have ?: Sized 𝔅 by apply nocell_sized.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ Tp". rewrite /read_copy.
    iDestruct (vplace_at_plug with "Tp") as (Hwf) "(#⧖ & ⧗p & Own)".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply fupd_wp. iMod (pkg_credits with "TIME ⧗ ⧖") as "[£ _]"; [solve_ndisj|].
    iModIntro. iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ κs])%I as "#Hg".
    { iApply (guards_transitive with "Ghalf Alv"). }
    wp_bind (pctx_vexpr K p).
    iApply (wp_vplace_racc _ K lt ty κs with "LFT PROPH UNIQ Hg H1 £ ⧖ ⧗p Own");
      [done|solve_ndisj|done|done|].
    rewrite /vplace_rcont.
    iIntros (l G2 dd dh gh ([w Hw] & ? & ?)) "#Guard G2 £ #Gho Cl".
    iDestruct (bytes_grd_view with "Guard") as (bs) "#Guard'"; [done|].
    iApply (wp_load_na_guarded_gen _ _ _ w G2
      (l ↦b bs ∗ ⌜ty_bytes ty (pctx_get K x₀) bs ∧ loc_aligned l (ty_align ty)⌝)
      (λ bs, ty_bytes ty (pctx_get K x₀) bs ∧ loc_aligned l (ty_align ty)) dd with "[$G2 $£]");
      [solve_ndisj|by intros ? [_ ?]|intros ? [??]; by eapply ty_bytes_decode| |].
    { iFrame "Guard'". iIntros "!> [Hbs %Hb]". iExists bs. iFrame "Hbs". iSplit; [done|].
      by iIntros "$". }
    iIntros "!> G2". iMod (fupd_mask_mono with "(Cl G2)") as "[Tp H1]"; [solve_ndisj|].
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iFrame "L Tp".
    iExists _. iSplit; [by rewrite eval_path_of_val|].
    rewrite -(val_own_intro_sep _ _ _ _ w D); [|done|done].
    iFrame "⧖". iDestruct (ty_gho_own_depth_mono _ dh gh D D with "Gho") as "[$ _]"; lia.
  Qed.

  Lemma type_read_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K}
      (lt: lty 𝔅) (ty: type 𝔅) κs :
    pctx_rleaf K lt ty κs → Copy ty → lctx_lft_alive E L (pctx_lft K ⊓ κs) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (!ᶜ{(ty_mty ty)} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K lt])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros Hl Hcopy0 Alv.
    iIntros (tid post mask iκs [[x₀ ζm] []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & _) Obs".
    iDestruct (tctx_elt_vplace_at with "Tp") as (v D Hp) "Tp".
    iDestruct "Tp" as "(% & #⧖ & Tp)". rewrite /read_copy.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    iApply (wp_wand with "[L ⧗ Tp]").
    { iApply (wp_read_place with "LFT LCNT TIME PROPH UNIQ E L ⧗ [Tp]"); [done..|by iFrame "∗#%"]. }
    iIntros (w) "(L & W & P)". iExists -[pctx_get K x₀; (x₀, ζm)]. iFrame "L I Obs W".
    iSplit; [|done]. iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
  Qed.

  (** The same at the shared reference at the root, from the address [la] of the root: the
      program of the projection rules ([type_read_proj_instr], [prd_shr]). *)
  Lemma type_read_vplace_pshr_root_addr_instr {ℭ 𝔅} E L I la pm κ (K2: pctx ℭ 𝔅) (lt: lty ℭ)
      (ty: type ℭ) κs :
    pctx_rleaf (PShr κ K2) lt ty κs → Copy ty → lctx_lft_alive E L (pctx_lft (PShr κ K2) ⊓ κs) →
    pctx_mflag K2 false = false → pctx_lnend K2 →
    typed_instr E L I +[MLitV (ptr_value la pm) ◁ₗ pctx_plug (PShr κ K2) lt]
      (!ᶜ{(ty_mty ty)} (pctx_expr K2 #la))
      (λ v, +[v ◁ᵥ ty; MLitV (ptr_value la pm) ◁ₗ pctx_plug (PShr κ K2) lt])
      (λ post '-[x], post -[pctx_get (PShr κ K2) x.1; x]).
  Proof.
    intros Hl Hcopy0 Alv Hmf Hln. assert (NoCell ℭ) by exact (copy_nocell ty).
    have HSz: Sized ℭ by apply nocell_sized.
    iIntros (tid post mask iκs [x []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & _) Obs".
    destruct x as [x₀ ζm]. rewrite /read_copy.
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have Hm : pctx_mok K2 false := pctx_mok_lnend K2 true false (pctx_mok_of_wf (PShr κ K2) lt false Hwf) Hmf Hln (or_introl (Is_true_true_1 _ HSz)).
    have Hp' := Hp. rewrite eval_path_of_val in Hp'. injection Hp' as <-.
    have ?: Closed [] (pctx_expr K2 #la) by apply pctx_expr_closed.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The first step gives the credits. *)
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ _". iApply wp_fupd.
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft (PShr κ K2) ⊓ κs])%I as "#Hg".
    { iApply (guards_transitive with "Ghalf Alv"). }
    wp_bind (pctx_expr K2 _).
    iApply (wp_vplace_racc_pshr_root_at _ κ K2 lt ty κs x₀ ζm D tid MKThin #la false _ (fractional.half γh)
      with "[] Hg H1 £ ⧖ ⧗p Own"); [done|solve_ndisj|done|by intros []|done|..].
    { iIntros (Hv). apply ptr_value_inj in Hv as [<- _]. iApply wp_value. iExists PMThin.
      iPureIntro. split_and!; [done|done|by intros []]. }
    rewrite /vplace_rcont.
    iIntros (l G2 dd dh gh ([w Hw] & ? & ?)) "#Guard G2 £ #Gho Cl".
    iDestruct (bytes_grd_view with "Guard") as (bs) "#Guard'"; [done|].
    iApply (wp_load_na_guarded_gen _ _ _ w G2
      (l ↦b bs ∗ ⌜ty_bytes ty (pctx_get (PShr κ K2) x₀) bs ∧ loc_aligned l (ty_align ty)⌝)
      (λ bs, ty_bytes ty (pctx_get (PShr κ K2) x₀) bs ∧ loc_aligned l (ty_align ty)) dd
      with "[$G2 $£]");
      [solve_ndisj|by intros ? [_ ?]|intros ? [??]; by eapply ty_bytes_decode| |].
    { iFrame "Guard'". iIntros "!> [Hbs %Hb]". iExists bs. iFrame "Hbs". iSplit; [done|].
      by iIntros "$". }
    iIntros "!> G2". iMod (fupd_mask_mono with "(Cl G2)") as "[Tp H1]"; [solve_ndisj|].
    iDestruct (vplace_at_own_intro with "Tp") as "Tp".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[pctx_get (PShr κ K2) x₀; (x₀, ζm)]. iFrame "L I Obs".
    iSplitR "Tp".
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ w D); [|done|done].
      iFrame "⧖". iDestruct (ty_gho_own_depth_mono _ dh gh D D with "Gho") as "[$ _]"; lia. }
    iSplit; [|done]. iExists _. by iFrame.
  Qed.
End read.
