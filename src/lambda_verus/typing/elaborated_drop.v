Import EqNotations.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type programs cont function uniq_drop drop_box lpath vplace
  place_own place_forget place_sum place_sum_any drop_flag maybe_moved.
From lrust.typing Require Import lft_contexts inv_context type_context tyapply place_res_rslv
  minirust_ops unit value_ctx place_proj place_deep place_sum_any_deep.
Set Default Proof Using "Type".

(** * Elaborated drops

[elaborated_drop t p kn ku] drops the owned place [p] along the drop tree [t]
([design_docs/elaborated-drop.md]), as rustc's drop elaboration ([DropStyle]): a dead part
([EDead]) is forgotten; a part dropped by its drop glue ([EStatic d f]) is lent to the function
[f] by a droppable borrow ([&uniq_droppable{κ} ty]) at a new local lifetime [κ] ([d]: the
function is dangling, [drop_glue_dangle_fn_ty]); an opened struct ([EOpenStruct], also the
arrays, structs of their elements) drops its fields in order; an opened enum ([EOpenEnum])
switches on its variant; an enum of a known variant ([EVariant i]) drops its payload; an
opened box ([EOpenBox fb t]) drops its pointee, then frees the box by the function [fb]
([drop_box_fn_ty]); a conditional drop ([ECond f t]) tests the drop flag [f] and drops along
[t] if it is set (a maybe-moved leaf with its linked flag, or a flag of known value). Every
part is dropped in place, and ends moved-out ([Moved]), so the
place ends as [Moved] of its folded type.

The drop ladder: when the drop of a part unwinds, the remaining parts are dropped in cleanup
mode, then control goes to the unwind continuation [ku]; an unwind in cleanup mode aborts
([Abort]). A box whose pointee's drop unwinds is still freed, in cleanup mode. The
continuations are closures of closed bodies ([ekont]): the cleanup continuation of the
remaining parts is the same closure for the drop of a part and for the cleanup of the part
before it. *)

Implicit Type 𝔄 𝔅: syn_type.

(** ** Drop trees *)

Inductive edt : syn_type → Type :=
| EDead {𝔄} : edt 𝔄
| EStatic {𝔄} (dangle: bool) (f: val) : edt 𝔄
| EOpenStruct {L 𝔄l} (ts: hlist edt 𝔄l) : edt (structₛ L 𝔄l)
| EOpenEnum {EL 𝔄l} (ts: hlist edt 𝔄l) : edt (enumₛ EL 𝔄l)
| EVariant {EL 𝔄l} (i: fin (length 𝔄l)) (t: edt (𝔄l !!ₗ i)) : edt (enumₛ EL 𝔄l)
| EOpenBox {𝔄} (fb: val) (t: edt 𝔄) : edt (boxₛ 𝔄)
(* A conditional drop (rustc's [DropStyle::Conditional]): if the drop flag [f] is set, the
   (initialized) leaf is dropped along [t]; otherwise nothing is done. *)
| ECond {𝔄} (f: val) (t: edt 𝔄) : edt 𝔄.

Global Arguments EDead {_}.
Global Arguments EStatic {_} _ _.

(** The induction principle, with the induction hypotheses for the children of the opened
    structs and enums. *)
Lemma edt_ind' (P: ∀ 𝔄, edt 𝔄 → Prop) :
  (∀ 𝔄, P 𝔄 EDead) → (∀ 𝔄 d f, P 𝔄 (EStatic d f)) →
  (∀ L 𝔄l (ts: hlist edt 𝔄l), HForall P ts → P _ (EOpenStruct (L:=L) ts)) →
  (∀ EL 𝔄l (ts: hlist edt 𝔄l), HForall P ts → P _ (EOpenEnum (EL:=EL) ts)) →
  (∀ EL 𝔄l i (t: edt (𝔄l !!ₗ i)), P _ t → P _ (EVariant (EL:=EL) i t)) →
  (∀ 𝔄 fb (t: edt 𝔄), P 𝔄 t → P _ (EOpenBox fb t)) →
  (∀ 𝔄 f (t: edt 𝔄), P 𝔄 t → P _ (ECond f t)) →
  ∀ 𝔄 t, P 𝔄 t.
Proof.
  intros H1 H2 H3 H4 H5 H6 H7.
  refine (fix FIX 𝔄 t := match t with
    | EDead => H1 _ | EStatic d f => H2 _ d f
    | EOpenStruct ts => H3 _ _ ts ((fix go {𝔄l} (ts: hlist edt 𝔄l) : HForall P ts :=
        match ts with +[] => HForall_nil _ | t +:: ts' => HForall_cons _ _ _ (FIX _ t) (go ts') end) _ ts)
    | EOpenEnum ts => H4 _ _ ts ((fix go {𝔄l} (ts: hlist edt 𝔄l) : HForall P ts :=
        match ts with +[] => HForall_nil _ | t +:: ts' => HForall_cons _ _ _ (FIX _ t) (go ts') end) _ ts)
    | EVariant i t => H5 _ _ i t (FIX _ t)
    | EOpenBox fb t => H6 _ fb t (FIX _ t)
    | ECond f t => H7 _ f t (FIX _ t)
    end).
Qed.

(** The tree may unwind: it has a drop glue or a box. *)
Fixpoint edt_unwinds {𝔄} (t: edt 𝔄) : bool :=
  match t with
  | EDead => false
  | EStatic _ _ => true
  | EOpenStruct ts => (fix go {𝔄l} (ts: hlist edt 𝔄l) : bool :=
      match ts with +[] => false | t' +:: ts' => edt_unwinds t' || go ts' end) _ ts
  | EOpenEnum ts => (fix go {𝔄l} (ts: hlist edt 𝔄l) : bool :=
      match ts with +[] => false | t' +:: ts' => edt_unwinds t' || go ts' end) _ ts
  | EVariant _ t' => edt_unwinds t'
  | EOpenBox _ _ => true
  | ECond _ t' => edt_unwinds t'
  end.

Fixpoint edts_unwinds {𝔄l} (ts: hlist edt 𝔄l) : bool :=
  match ts with +[] => false | t' +:: ts' => edt_unwinds t' || edts_unwinds ts' end.

Lemma edt_unwinds_struct L {𝔄l} (ts: hlist edt 𝔄l) :
  edt_unwinds (EOpenStruct (L:=L) ts) = edts_unwinds ts.
Proof. induction ts as [|??? ts IH]; [done|]. by rewrite /= -IH. Qed.

Lemma edt_unwinds_enum EL {𝔄l} (ts: hlist edt 𝔄l) :
  edt_unwinds (EOpenEnum (EL:=EL) ts) = edts_unwinds ts.
Proof. induction ts as [|??? ts IH]; [done|]. by rewrite /= -IH. Qed.

Lemma edts_unwinds_cons_l {𝔄 𝔄l} (t: edt 𝔄) (ts: hlist edt 𝔄l) :
  edt_unwinds t → edts_unwinds (t +:: ts).
Proof. intros H. apply Is_true_eq_left, orb_true_iff. left. by apply Is_true_eq_true. Qed.

Lemma edts_unwinds_cons_r {𝔄 𝔄l} (t: edt 𝔄) (ts: hlist edt 𝔄l) :
  edts_unwinds ts → edts_unwinds (t +:: ts).
Proof. intros H. apply Is_true_eq_left, orb_true_iff. right. by apply Is_true_eq_true. Qed.

Lemma edts_unwinds_lookup {𝔄l} (ts: hlist edt 𝔄l) i : edt_unwinds (ts +!! i) → edts_unwinds ts.
Proof.
  induction ts as [|𝔅 𝔄l t ts IH]; [by inv_fin i|]. inv_fin i; simpl.
  - intros H. apply Is_true_eq_left, orb_true_iff. left. by apply Is_true_eq_true.
  - intros j H. apply Is_true_eq_left, orb_true_iff. right. by apply Is_true_eq_true, (IH j).
Qed.

(** ** The program *)

(** A continuation without arguments, and a return continuation (its argument is ignored):
    the closures of closed bodies. *)
Definition ekont (e: expr) : expr := Rec BAnon [] e.
Definition ekont_ret (e: expr) : expr := Rec BAnon [BAnon] e.
(** A jump without arguments. *)
Definition ejump (k: expr) : expr := (jump: k [])%E.
(** Forgetting a node whose parts are moved-out ([type_forget_place_instr]), then [e]. *)
Definition enorm (e: expr) : expr := ((Skip;; Skip);; e)%E.

(** The call of a drop function [f] (of a drop glue or a box) at the place [r], through a
    droppable borrow at a new local lifetime, which ends after the call on both paths; the
    unwind path continues with [ku], or aborts in cleanup mode ([None]). *)
Definition edrop_call (f: val) (r: place_expr) (kn: expr) (ku: option expr) : expr :=
  (Newlft;;
   let: "_eb" := &ᵘ (pe_ptr r) in
   let: "_ef" := f in
   call: "_ef" ["_eb"] → (ekont_ret (Endlft;; ejump kn))
     ⇝ (ekont (match ku with Some u => Endlft;; ejump u | None => Abort end)))%E.

(** The list [𝔄l] with [𝔄] at its end (the fields before the next one). *)
Definition lsnoc (𝔄l: syn_typel) (𝔄: syn_type) : syn_typel := 𝔄l ++ [𝔄].

(** The drop of the place [r] along [t], with the normal continuation [kn] and the unwind
    continuation [ku] ([None]: cleanup mode). *)
Fixpoint edrop {𝔄} (t: edt 𝔄) (r: place_expr) (kn: expr) (ku: option expr) {struct t} : expr :=
  match t with
  | EDead => enorm (ejump kn)
  | EStatic _ f => edrop_call f r kn ku
  | @EOpenStruct L _ ts =>
      (fix go (𝔄lb: syn_typel) {𝔄la} (ts: hlist edt 𝔄la) (kn: expr) (ku: option expr) : expr :=
        match ts with
        | +[] => enorm (ejump kn)
        | @hcons _ _ 𝔅 𝔄la' t' ts' =>
            edrop t' (PEField (struct_goffset L false (𝔄lb ++ 𝔅 :: 𝔄la') PMThin (length 𝔄lb)) MKThin r)
              (ekont (go (lsnoc 𝔄lb 𝔅) ts' kn ku))
              ((λ u, ekont (go (lsnoc 𝔄lb 𝔅) ts' u None)) <$> ku)
        end) [] _ ts kn ku
  | @EOpenEnum EL 𝔄l ts =>
      (case: GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pe_addr r) of
        vec_to_list (plistc_to_vec
          ((fix go (j: nat) {𝔄la} (ts: hlist edt 𝔄la) : plistc expr 𝔄la :=
            match ts with
            | +[] => -[]
            | t' +:: ts' =>
                edrop t' (PEField (enum_offset EL 𝔄l j) MKThin (PEDowncast j r))
                  (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku) -:: go (S j) ts'
            end) 0%nat _ ts)))%E
  | @EVariant EL 𝔄l i t' =>
      edrop t' (PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i r))
        (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku)
  | @EOpenBox 𝔅 fb t' =>
      edrop t' (PEPtr 𝔅 r) (ekont (edrop_call fb r kn ku))
        ((λ u, ekont (edrop_call fb r u None)) <$> ku)
  | ECond f t' =>
      (* The read of the flag local [f] ([pctx_vexpr (PLocal 1 PHole) f], [wp_if_dflag]). *)
      (if: !ᶜ{syn_mty boolₛ} (pe_addr (PEAt f))
       then edrop t' r kn ku else ejump kn)%E
  end.

(** The fields of an opened struct, from the field [length 𝔄lb]. *)
Fixpoint edrop_fields (L: struct_layout) (r: place_expr) (𝔄lb: syn_typel) {𝔄la}
    (ts: hlist edt 𝔄la) (kn: expr) (ku: option expr) : expr :=
  match ts with
  | +[] => enorm (ejump kn)
  | @hcons _ _ 𝔅 𝔄la' t' ts' =>
      edrop t' (PEField (struct_goffset L false (𝔄lb ++ 𝔅 :: 𝔄la') PMThin (length 𝔄lb)) MKThin r)
        (ekont (edrop_fields L r (lsnoc 𝔄lb 𝔅) ts' kn ku))
        ((λ u, ekont (edrop_fields L r (lsnoc 𝔄lb 𝔅) ts' u None)) <$> ku)
  end.

(** The branches of an opened enum, from the variant [j]. *)
Fixpoint edrop_branches (EL: enum_layout) (𝔄l: syn_typel) (r: place_expr) (kn: expr)
    (ku: option expr) (j: nat) {𝔄la} (ts: hlist edt 𝔄la) : plistc expr 𝔄la :=
  match ts with
  | +[] => -[]
  | t' +:: ts' =>
      edrop t' (PEField (enum_offset EL 𝔄l j) MKThin (PEDowncast j r))
        (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku) -::
        edrop_branches EL 𝔄l r kn ku (S j) ts'
  end.

Lemma edrop_struct_eq L {𝔄l} (ts: hlist edt 𝔄l) r kn ku :
  edrop (EOpenStruct (L:=L) ts) r kn ku = edrop_fields L r [] ts kn ku.
Proof.
  rewrite /=. generalize (@nil syn_type) as 𝔄lb. revert kn ku.
  induction ts as [|𝔅 𝔄l t ts IH]; intros kn ku 𝔄lb; [done|]. cbn [edrop_fields].
  destruct ku; rewrite /fmap /option_fmap /option_map -!IH; reflexivity.
Qed.

Local Lemma edrop_branches_fix EL 𝔄l r kn ku {𝔄la} (ts: hlist edt 𝔄la) j :
  (fix go (j: nat) {𝔄la} (ts: hlist edt 𝔄la) : plistc expr 𝔄la :=
    match ts with
    | +[] => -[]
    | t' +:: ts' =>
        edrop t' (PEField (enum_offset EL 𝔄l j) MKThin (PEDowncast j r))
          (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku) -:: go (S j) ts'
    end) j _ ts = edrop_branches EL 𝔄l r kn ku j ts.
Proof.
  induction ts as [|𝔅 𝔄la t ts IH] in j |- *; [done|]. cbn [edrop_branches]. by rewrite -IH.
Qed.

Lemma edrop_enum_eq EL {𝔄l} (ts: hlist edt 𝔄l) r kn ku :
  edrop (EOpenEnum (EL:=EL) ts) r kn ku =
    (case: GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pe_addr r) of
      vec_to_list (plistc_to_vec (edrop_branches EL 𝔄l r kn ku 0 ts)))%E.
Proof.
  rewrite /=. by rewrite edrop_branches_fix.
Qed.

Lemma edrop_branches_lookup EL 𝔄l r kn ku j {𝔄la} (ts: hlist edt 𝔄la) (i: fin (length 𝔄la)) :
  edrop_branches EL 𝔄l r kn ku j ts -!! i =
    edrop (ts +!! i) (PEField (enum_offset EL 𝔄l (j + i)) MKThin (PEDowncast (j + i) r))
      (ekont (enorm (ejump kn))) ((λ u, ekont (enorm (ejump u))) <$> ku).
Proof.
  induction ts as [|𝔅 𝔄la t ts IH] in j, i |- *; [by inv_fin i|].
  inv_fin i; [by rewrite Nat.add_0_r|]. intros i. simpl. by rewrite IH Nat.add_succ_r.
Qed.

(** ** Closedness *)

Section closed.
  Lemma is_closed_nil_weaken X e : Closed [] e → is_closed X e.
  Proof. intros. eapply is_closed_weaken; [done|]. apply list_subseteq_nil. Qed.

  Lemma ekont_closed e : Closed [] e → Closed [] (ekont e).
  Proof. done. Qed.

  Lemma edrop_call_closed f r kn ku :
    pe_closed [] r → Closed [] kn → (∀ u, ku = Some u → Closed [] u) →
    Closed [] (edrop_call f r kn ku).
  Proof.
    intros Hr Hn Hu. rewrite /edrop_call /ekont /ekont_ret /Closed /=.
    destruct ku as [u|]; rewrite /ejump /=; repeat (apply andb_True; split); try done;
      try apply is_closed_of_val; try by apply is_closed_nil_weaken.
    - by apply is_closed_nil_weaken, Hu.
    - by apply pe_ptr_closed.
    - by apply pe_ptr_closed.
  Qed.

  Lemma enorm_jump_closed kn : Closed [] kn → Closed [] (enorm (ejump kn)).
  Proof.
    intros. rewrite /enorm /ejump /Closed /=. repeat (apply andb_True; split); try done;
      by apply is_closed_nil_weaken.
  Qed.

  Lemma edrop_branches_closed EL 𝔄l r kn ku j {𝔄la} (ts: hlist edt 𝔄la) :
    HForall (λ 𝔄 t, ∀ r kn ku, pe_closed [] r → Closed [] kn → (∀ u, ku = Some u → Closed [] u) →
      Closed [] (edrop (𝔄:=𝔄) t r kn ku)) ts →
    pe_closed [] r → Closed [] kn → (∀ u, ku = Some u → Closed [] u) →
    Is_true (forallb (is_closed []) (edrop_branches EL 𝔄l r kn ku j ts)).
  Proof.
    intros IH Hr Hn Hu. induction IH as [|𝔅 𝔄la t ts Ht _ IHts] in j |- *; [done|].
    cbn [edrop_branches plistc_to_vec vec_to_list forallb]. apply andb_True; split; [|apply IHts].
    apply Ht; [done|apply enorm_jump_closed in Hn; by rewrite /ekont /Closed /=|].
    intros u' Hu'. destruct ku as [u|]; simplify_eq/=. rewrite /ekont /Closed /=.
    by apply enorm_jump_closed, Hu.
  Qed.

  Lemma edrop_closed {𝔄} (t: edt 𝔄) :
    ∀ r kn ku, pe_closed [] r → Closed [] kn → (∀ u, ku = Some u → Closed [] u) →
    Closed [] (edrop t r kn ku).
  Proof.
    induction t as [𝔄|𝔄 d f|L 𝔄l ts IH|EL 𝔄l ts IH|EL 𝔄l i t IH|𝔄 fb t IH|𝔄 f t IH] using edt_ind';
      intros r kn ku Hr Hn Hu.
    - by apply enorm_jump_closed.
    - by apply edrop_call_closed.
    - rewrite edrop_struct_eq. generalize (@nil syn_type) as 𝔄lb.
      induction IH as [|𝔅 𝔄la t ts Ht _ IHts] in kn, ku, Hn, Hu |- *; intros 𝔄lb.
      + by apply enorm_jump_closed.
      + simpl. apply Ht; [done| |].
        * apply ekont_closed. by apply IHts.
        * intros u' Hu'. destruct ku as [u|]; simplify_eq/=. rewrite /ekont /Closed /=.
          apply ekont_closed. apply IHts; [by apply Hu|done].
    - rewrite edrop_enum_eq /Closed /=. apply andb_True; split; [by apply pe_addr_closed|].
      by apply edrop_branches_closed.
    - apply IH; [done| |].
      + apply enorm_jump_closed in Hn. by rewrite /ekont /Closed /=.
      + intros u' Hu'. destruct ku as [u|]; simplify_eq/=. rewrite /ekont /Closed /=.
        by apply enorm_jump_closed, Hu.
    - apply IH; [done| |].
      + by apply ekont_closed, edrop_call_closed.
      + intros u' Hu'. destruct ku as [u|]; simplify_eq/=.
        apply ekont_closed, edrop_call_closed; [done|by apply Hu|done].
    - have ? : Closed [] (edrop t r kn ku) by apply IH.
      rewrite /Closed /= /ejump. repeat (apply andb_True; split); try done;
        try apply is_closed_of_val; by apply is_closed_nil_weaken.
  Qed.
  Lemma edrop_fields_closed L r 𝔄lb {𝔄la} (ts: hlist edt 𝔄la) kn ku :
    pe_closed [] r → Closed [] kn → (∀ u, ku = Some u → Closed [] u) →
    Closed [] (edrop_fields L r 𝔄lb ts kn ku).
  Proof.
    intros Hr. induction ts as [|𝔅 𝔄la t ts IH] in 𝔄lb, kn, ku |- *; intros Hn Hu.
    - by apply enorm_jump_closed.
    - apply edrop_closed; [done| |].
      + apply ekont_closed. by apply IH.
      + intros u' Hu'. destruct ku as [u|]; simplify_eq/=.
        apply ekont_closed. apply IH; [by apply Hu|done].
  Qed.
End closed.

(** ** The typing of a call of a drop function *)

Section edrop_call.
  Context `{!typeG Σ}.

  (** The parameters of a drop function of [ty] that may dangle ([d]: only [κ] is live) or not
      (the implied bounds). *)
  Definition edrop_fp {𝔇} (d: bool) (ty: type 𝔇) (κ: lft) : fn_params [uniq_dropₛ 𝔇] unitₛ :=
    FPg ∅ +[&uniq_droppable{κ} ty]%T ()%T AtomicClosed (if d then Some [κ] else None).

  (** The call of a drop function at a borrow of the place [lt0] at the hole of [K]: a
      borrow rule [Hb] gives the droppable borrow of [tyb] and leaves the hole drop-blocked at
      [tyd]; once the local lifetime has ended, the hole is moved-out ([Moved tyd]), on both
      paths. *)
  Lemma edrop_call_type {𝔅 𝔄 𝔄l ℭ 𝔇} E L Il ϝ' (C: cctx ℭ) p n (K: pctx 𝔅 𝔄)
      `{!PctxOwnedPath K} `{!PctxUExcl K} (lt0: lty 𝔅) (tyb: type 𝔇) (tyd: type 𝔅) (d: bool) κl
      (spec: fn_spec [uniq_dropₛ 𝔇] unitₛ unitₛ) f (T: tctx 𝔄l) (kn: val) (ku: option val) trn tru
      (trb: lft → predl_trans [oplaceₛ 𝔄] [uniq_dropₛ 𝔇; oplaceₛ 𝔄]) :
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} pctx_plug K (Moved tyd) +:: T in
    Closed [] (pctx_vptr (PLocal n K) p) →
    Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I → Forall (lctx_lft_alive E L) κl →
    (∀ κ, typed_instr E (κ ⊑ₗ κl :: L) I +[p ◁ₗown{n} pctx_plug K lt0]
       (&ᵘ (pctx_vptr (PLocal n K) p))
       (λ w, +[w ◁ᵥ &uniq_droppable{κ} tyb; p ◁ₗown{n} pctx_plug K (DropBlocked tyd κ)]) (trb κ)) →
    (∀ κ post x mask π, (∀ b, post -[b; x] mask π) → trb κ post -[x] mask π) →
    typed_val f (fn true (edrop_fp d tyb) spec) (f, ()) →
    (∀ post post_u al mask π, post () mask π ∧ post_u mask π → spec () post post_u al mask π) →
    (∀ κ ϝ, elctx_sat (map (λ κ', ϝ ⊑ₑ κ') (κ :: L.*1.*1) ++ E) (κ ⊑ₗ κl :: L)
      (fp_E (edrop_fp d tyb κ) ϝ)) →
    kn ◁cont{L, I, T'} trn ∈ C → (∀ u, ku = Some u → u ◁cont{L, I, T'} tru ∈ C) →
    ⊢ typed_body E L I C (p ◁ₗown{n} pctx_plug K lt0 +:: T)
        (edrop_call f (pctx_place (PLocal n K) (PEVal p)) kn (of_val <$> ku))
        (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
           (is_Some ku → tru post (y -:: xl) mask π))%type.
  Proof.
    intros I T' Hc HL HI Hκl Hb Hbt Hf Hspec HE Hkn Hku.
    set kr := RecV BAnon [BAnon] (Endlft;; jump: kn [])%E.
    set eu := (match of_val <$> ku with Some u => Endlft;; jump: u [] | None => Abort end)%E.
    have Heu : Closed [] eu by destruct ku; rewrite /eu /=; apply _.
    set kx := RecV BAnon [] eu.
    rewrite /edrop_call /ekont_ret /ekont /ejump -/eu.
    change (pe_ptr (pctx_place (PLocal n K) (PEVal p))) with (pctx_vptr (PLocal n K) p).
    tyapply (type_newlft κl). iIntros (κ).
    have HL' : Forall (lctx_lft_alive E (κ ⊑ₗ κl :: L)) (κ ⊑ₗ κl :: L).*1.*1.
    { constructor.
      - eapply lctx_lft_alive_local; [by left|]. eapply Forall_impl; [exact Hκl|].
        intros. by apply lctx_lft_alive_cons.
      - eapply Forall_impl; [exact HL|]. intros. by apply lctx_lft_alive_cons. }
    have HI' : lctx_ictx_alive E (κ ⊑ₗ κl :: L) I by apply lctx_ictx_alive_cons.
    tyapply typed_body_impl; last first.
    { tyapply type_let.
      { exact (Hb κ). }
      { eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      { reflexivity. }
      iIntros (vb). simpl_subst.
      tyapply type_let.
      { apply Hf. }
      { apply tctx_extract_ctx_nil. }
      { reflexivity. }
      iIntros (vf). simpl_subst.
      (* The return continuation: the local lifetime ends, the hole is moved-out. *)
      iApply (type_cont_val [BAnon] (Endlft;; jump: kn [])%E
        (λ v: vec val 1, vhd v ◁ᵥ ()%T +:: p ◁ₗown{n} pctx_plug K (DropBlocked tyd κ) +:: T)
        (λ post '(_ -:: _ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π)
        (κ ⊑ₗ κl :: L) I); last first.
      { iIntros (vl). inv_vec vl=> vr. rewrite /subst_v /=.
        tyapply typed_body_impl; last first.
        { tyapply (type_endlft _ _ _ _ κ).
          { apply resolve_unblock_tctx_just. }
          { apply unblock_tctx_cons_just. apply unblock_tctx_oplace_drop; [done|done|]. apply unblock_tctx_just. }
          tyapply typed_body_tctx_incl. { apply tctx_incl_resolve_head. }
          tyexact (type_jump_ctx T' _ [#]). done. }
        intros post [r [x xl]] mask π Hπ. simpl. intros [r' [x' xl']] (-> & -> & ->). by apply Hπ. }
      (* The unwind continuation. *)
      iApply (type_cont_val [] eu (λ _: vec val 0, p ◁ₗown{n} pctx_plug K (DropBlocked tyd κ) +:: T)
        (λ post '(_ -:: xl), λ mask π, ∀ y, is_Some ku → tru post (y -:: xl) mask π)
        (κ ⊑ₗ κl :: L) I); last first.
      { iIntros (vl). inv_vec vl. rewrite /subst_v /= /eu. destruct ku as [u|].
        - tyapply typed_body_impl; last first.
          { tyapply (type_endlft _ _ _ _ κ).
            { apply resolve_unblock_tctx_just. }
            { apply unblock_tctx_oplace_drop; [done|done|]. apply unblock_tctx_just. }
            tyexact (type_jump_ctx T' _ [#]). by apply elem_of_list_further, (Hku u). }
          intros post [x xl] mask π Hπ. simpl. intros [x' xl'] [-> ->]. by apply Hπ.
        - tyapply typed_body_impl; [|tyexact type_abort]. by intros. }
      (* The call. *)
      iApply (type_call_unwind κ (edrop_fp d tyb) spec vf [vb: expr] _ kr kx).
        - exact HL'.
        - exact HI'.
        - eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|].
          eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil].
        - intros ϝ. apply (HE κ ϝ).
        - by apply elem_of_list_further, elem_of_list_here.
        - intros ret. apply tctx_incl_refl.
        - by apply elem_of_list_here.
        - apply tctx_incl_refl. }
    intros post [x xl] mask π Hπ. rewrite /compose /trans_tail /trans_upper /=.
    apply Hbt. intros b. simpl. apply Hspec. split.
    - intros y. apply Hπ.
    - intros y Hs. by apply Hπ.
  Qed.
End edrop_call.

(** ** The judgment *)

Section edt_ok.
  Context `{!typeG Σ}.

  (** [edt_okk E L Fs Fk t lt]: the tree [t] lines up with the place type [lt]: a dead part is a
      place that owns its bytes ([lty_forget]); a part dropped by its drop glue [f] is a sized
      leaf [OfTy ty], [f] has the type of a drop function of [ty] that may unwind, dangling
      or with the implied bounds (then the lifetimes of [ty] are alive and [ty_E ty] holds);
      an opened struct is an unfolded struct of places of the fields; an opened enum is a leaf
      of an enum, each variant dropped by its subtree ([ws]: values of the payloads, the
      defaults of the payload contexts [PSum]), or a sum place at a variant [i] whose
      discriminant can be read, of which only the subtree [i] is used ([w]: as [ws]; the code
      after a join whose signatures fix the variant); an enum of a known variant is a sum
      place at the variant ([w]: as [ws]); an opened box is an unfolded box with a sized pointee whose
      block has the size of the pointee, freed by a function [fb] of [drop_box_fn_ty]; a
      conditional drop is a maybe-moved leaf whose linked flag is in [Fs], or is at a flag of
      known value in [Fk] (the unlinked flags [kflags Fk]): along [t] if it is [true], at a
      moved-out leaf if it is [false]. *)
  Inductive edt_okk (E: elctx) (L: llctx) (Fs: list (val * dflag_id))
      (Fk: list (val * dflag_id * bool)) :
      ∀ {𝔄}, edt 𝔄 → lty 𝔄 → Prop :=
  | edt_ok_dead {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) : lty_forget lt → edt_okk E L Fs Fk EDead lt
  | edt_ok_static_dangle {𝔄} `{!Sized 𝔄} (ty: type 𝔄) f :
      typed_val f (drop_glue_dangle_fn_ty ty) (f, ()) → edt_okk E L Fs Fk (EStatic true f) (OfTy ty)
  | edt_ok_static_live {𝔄} `{!Sized 𝔄} (ty: type 𝔄) f :
      typed_val f (drop_glue_fn_ty ty) (f, ()) → elctx_sat E L (ty_E ty) →
      lctx_lft_alive E L (ty_lft ty) → edt_okk E L Fs Fk (EStatic false f) (OfTy ty)
  | edt_ok_struct {Lay 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) :
      edt_oksk E L Fs Fk ts lts → edt_okk E L Fs Fk (EOpenStruct (L:=Lay) ts) (StructLty Lay lts)
  | edt_ok_enum {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) (ws: plist (~~) 𝔄l) :
      (∀ i, edt_okk E L Fs Fk (ts +!! i) (OfTy (tyl +!! i))) →
      edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (OfTy (enum_ty EL tyl))
  (* An enum at any variant ([design_docs/multi-variant-sum.md], §3.6): its discriminant can be
     read ([sumany_discr]). *)
  | edt_ok_enum_any {EL 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) (ws: plist (~~) 𝔄l) :
      sumany_discr EL lts → (∀ i, edt_okk E L Fs Fk (ts +!! i) (lts +!! i)) →
      edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (SumAnyLty EL lts)
  (* An opened enum at a known variant [i]: the switch takes branch [i]; the discriminant can be
     read from the rest of the bytes of the variant, or with the payload if it owns its bytes. *)
  | edt_ok_enum_known {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) (i: fin (length 𝔄l))
      (w: ~~ (𝔄l !!ₗ i)) (lt: lty (𝔄l !!ₗ i)) :
      discr_rest EL 𝔄l i ∨ lty_forget lt → edt_okk E L Fs Fk (ts +!! i) lt →
      edt_okk E L Fs Fk (EOpenEnum (EL:=EL) ts) (SumLty EL tyl i lt)
  | edt_ok_variant {EL 𝔄l} (tyl: typel 𝔄l) (i: fin (length 𝔄l)) (w: ~~ (𝔄l !!ₗ i))
      (t: edt (𝔄l !!ₗ i)) (lt: lty (𝔄l !!ₗ i)) :
      edt_okk E L Fs Fk t lt → edt_okk E L Fs Fk (EVariant (EL:=EL) i t) (SumLty EL tyl i lt)
  | edt_ok_box {𝔅} `{!Sized 𝔅} m (fb: val) (t: edt 𝔅) (lt: lty 𝔅) :
      m = syn_bsize 𝔅 → typed_val fb (drop_box_fn_ty (syn_ulm 𝔅)) (fb, ()) → edt_okk E L Fs Fk t lt →
      edt_okk E L Fs Fk (EOpenBox fb t) (OwnPtrLty m lt)
  (* A maybe-moved leaf whose flag [f] (named [φ]) is in [Fs] ([design_docs/maybe-moved.md],
     §4.8): the initialized leaf is dropped along [t]. *)
  | edt_ok_cond {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
      (f, φ) ∈ Fs → edt_okk E L Fs Fk t (OfTy ty) → edt_okk E L Fs Fk (ECond f t) (MaybeMoved φ ty)
  (* A conditional drop at a flag [f] known to be [true] (in [Fk]): the place is dropped along [t]. *)
  | edt_ok_cond_known_true {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (lt: lty 𝔄) :
      (f, φ, true) ∈ Fk → edt_okk E L Fs Fk t lt → edt_okk E L Fs Fk (ECond f t) lt
  (* A conditional drop at a flag [f] known to be [false] (in [Fk]): the place is moved-out. *)
  | edt_ok_cond_known_false {𝔄} `{!Sized 𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
      (f, φ, false) ∈ Fk → edt_okk E L Fs Fk (ECond f t) (Moved ty)
  with edt_oksk (E: elctx) (L: llctx) (Fs: list (val * dflag_id))
      (Fk: list (val * dflag_id * bool)) :
      ∀ {𝔄l}, hlist edt 𝔄l → hlist lty 𝔄l → Prop :=
  | edt_oks_nil : edt_oksk E L Fs Fk +[] +[]
  | edt_oks_cons {𝔄 𝔄l} (t: edt 𝔄) (ts: hlist edt 𝔄l) (lt: lty 𝔄) (lts: hlist lty 𝔄l) :
      edt_okk E L Fs Fk t lt → edt_oksk E L Fs Fk ts lts → edt_oksk E L Fs Fk (t +:: ts) (lt +:: lts).

  (* [Fk] is implicit in the constructors. *)
  Global Arguments edt_ok_dead _ _ _ {_ _ _}.
  Global Arguments edt_ok_static_dangle _ _ _ {_ _ _}.
  Global Arguments edt_ok_static_live _ _ _ {_ _ _}.
  Global Arguments edt_ok_struct _ _ _ {_ _ _}.
  Global Arguments edt_ok_enum _ _ _ {_ _ _}.
  Global Arguments edt_ok_enum_any _ _ _ {_ _ _}.
  Global Arguments edt_ok_enum_known _ _ _ {_ _ _}.
  Global Arguments edt_ok_variant _ _ _ {_ _ _}.
  Global Arguments edt_ok_box _ _ _ {_ _ _}.
  Global Arguments edt_ok_cond _ _ _ {_ _ _}.
  Global Arguments edt_ok_cond_known_true _ _ _ {_ _ _}.
  Global Arguments edt_ok_cond_known_false _ _ _ {_ _ _}.
  Global Arguments edt_oks_nil _ _ _ {_}.
  Global Arguments edt_oks_cons _ _ _ {_ _ _}.

  Scheme edt_ok_mut := Induction for edt_okk Sort Prop
  with edt_oks_mut := Induction for edt_oksk Sort Prop.

  Lemma edt_ok_sized E L Fs Fk {𝔄} (t: edt 𝔄) lt : edt_okk E L Fs Fk t lt → Sized 𝔄.
  Proof. by destruct 1. Qed.
End edt_ok.

(** Without known flags. *)
Notation edt_okf E L Fs := (edt_okk E L Fs []).
Notation edt_oksf E L Fs := (edt_oksk E L Fs []).

(** Without drop flags. *)
Notation edt_ok E L := (edt_okf E L []).
Notation edt_oks E L := (edt_oksf E L []).

(** ** Drop flags in the context *)

Section dflags.
  Context `{!typeG Σ}.

  (** The linked flags of [Fs], of unknown values. *)
  Fixpoint dflags (Fs: list (val * dflag_id)) : tctx (replicate (length Fs) dflagₛ) :=
    match Fs return tctx (replicate (length Fs) dflagₛ) with
    | [] => +[]
    | (f, φ) :: Fs' => of_val f ◁ᵇ{φ, true} None +:: dflags Fs'
    end.

  (** The context [T] holds the linked flags of [Fs]: each can be taken out and put back at
      the same value. *)
  Definition dflags_in (Fs: list (val * dflag_id)) {𝔄l} (T: tctx 𝔄l) : Prop :=
    Forall (λ fφ: val * dflag_id, ∀ tid xl, tctx_interp tid T xl ⊢
      ∃ x, tctx_elt_interp tid (of_val fφ.1 ◁ᵇ{fφ.2, true} None) x ∗
        (tctx_elt_interp tid (of_val fφ.1 ◁ᵇ{fφ.2, true} None) x -∗ tctx_interp tid T xl)) Fs.

  Lemma dflags_in_cons_ctx Fs {𝔄 𝔄l} (t: tctx_elt 𝔄) (T: tctx 𝔄l) :
    dflags_in Fs T → dflags_in Fs (t +:: T).
  Proof.
    intros HT. eapply Forall_impl; [exact HT|]. intros fφ H tid [x xl]. iIntros "[A T]".
    iDestruct (H with "T") as (y) "[F W]". iExists y. iFrame "F". iIntros "F".
    iFrame "A". by iApply "W".
  Qed.

  Lemma dflags_in_dflags Fs {𝔄l} (T: tctx 𝔄l) : dflags_in Fs (dflags Fs h++ T).
  Proof.
    induction Fs as [|[f φ] Fs IH]; [constructor|]. constructor.
    - intros tid [x xl]. iIntros "[F T]". iExists x. iFrame "F". iIntros "F". iFrame.
    - by apply dflags_in_cons_ctx.
  Qed.

  (** The unlinked flags of [Fk], of known values. *)
  Fixpoint kflags (Fk: list (val * dflag_id * bool)) : tctx (replicate (length Fk) dflagₛ) :=
    match Fk return tctx (replicate (length Fk) dflagₛ) with
    | [] => +[]
    | (f, φ, b) :: Fk' => of_val f ◁ᵇ{φ} b +:: kflags Fk'
    end.

  (** The context [T] holds the unlinked flags of [Fk] at their known values: each can be
      taken out and put back at the same value. *)
  Definition kflags_in (Fk: list (val * dflag_id * bool)) {𝔄l} (T: tctx 𝔄l) : Prop :=
    Forall (λ fφb: val * dflag_id * bool, ∀ tid xl, tctx_interp tid T xl ⊢
      ∃ x, tctx_elt_interp tid (of_val fφb.1.1 ◁ᵇ{fφb.1.2} fφb.2) x ∗
        (tctx_elt_interp tid (of_val fφb.1.1 ◁ᵇ{fφb.1.2} fφb.2) x -∗ tctx_interp tid T xl)) Fk.

  Lemma kflags_in_cons_ctx Fk {𝔄 𝔄l} (t: tctx_elt 𝔄) (T: tctx 𝔄l) :
    kflags_in Fk T → kflags_in Fk (t +:: T).
  Proof.
    intros HT. eapply Forall_impl; [exact HT|]. intros fφb H tid [x xl]. iIntros "[A T]".
    iDestruct (H with "T") as (y) "[F W]". iExists y. iFrame "F". iIntros "F".
    iFrame "A". by iApply "W".
  Qed.

  Lemma kflags_in_app_ctx Fk {𝔄l 𝔅l} (T0: tctx 𝔄l) (T: tctx 𝔅l) :
    kflags_in Fk T → kflags_in Fk (T0 h++ T).
  Proof. intros HT. induction T0; [done|]. by apply kflags_in_cons_ctx. Qed.

  Lemma kflags_in_kflags Fk {𝔄l} (T: tctx 𝔄l) : kflags_in Fk (kflags Fk h++ T).
  Proof.
    induction Fk as [|[[f φ] b] Fk IH]; [constructor|]. constructor.
    - intros tid [x xl]. iIntros "[F T]". iExists x. iFrame "F". iIntros "F". iFrame.
    - by apply kflags_in_cons_ctx.
  Qed.
End dflags.

(** ** The typing of the drop of a subtree *)

Section edrop_typing.
  Context `{!typeG Σ}.
  (** The drop flags of the conditional drops ([ECond]): linked, and known. *)
  Context (Fs: list (val * dflag_id)) (Fk: list (val * dflag_id * bool)).

  (** The paths of the drop of a subtree have no union field step that sees the hole
      ([pctx_xseen K = false]): their unions are above a pointer step ([PctxUExcl K]), and a
      leaf with cells may be moved out ([PctxMoveNoCell]). *)
  Local Lemma pctx_hasptr_region {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_in_region K = false → pctx_hasptr K = true.
  Proof. induction K; simpl; try done; auto. Qed.

  Local Lemma pctx_xseen_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_xseen K = false → PctxUExcl K.
  Proof.
    rewrite /PctxUExcl. induction K; cbn [pctx_xseen pctx_uexcl]; intros H; try done; try by apply IHK.
    apply orb_false_iff in H as [Hr Hx]. rewrite (pctx_hasptr_region K Hr) /=. by apply IHK.
  Qed.

  Local Lemma pctx_in_region_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_in_region (pctx_app K1 K2) = pctx_in_region K1 && pctx_in_region K2.
  Proof. induction K1; simpl; try done; by rewrite IHK1. Qed.

  Local Lemma pctx_xseen_app {ℭ 𝔅 𝔄} (K1: pctx 𝔅 𝔄) (K2: pctx ℭ 𝔅) :
    pctx_xseen K1 = false → pctx_xseen K2 = false → pctx_xseen (pctx_app K1 K2) = false.
  Proof.
    induction K1; cbn [pctx_app pctx_xseen]; intros H1 H2; try done; try by apply IHK1.
    apply orb_false_iff in H1 as [Hr Hx]. apply orb_false_iff. split; [|by apply IHK1].
    by rewrite pctx_in_region_app Hr.
  Qed.

  (** The drop of the subtree [t] at the hole of the owned path [K]: the hole ends moved-out
      at its folded type, then [kn]; or (if [t] may unwind and [ku] is given) the drop unwinds:
      the hole is moved-out as well, then [ku]. *)
  Definition edrop_stmt (E: elctx) (L: llctx) {𝔅} (t: edt 𝔅) (lt: lty 𝔅) : Prop :=
    ∀ 𝔄 𝔄l ℭ (_: Sized 𝔄) (K: pctx 𝔅 𝔄) (_: PctxOwnedPath K) (_: pctx_xseen K = false) n p (T: tctx 𝔄l) Il ϝ'
      (C: cctx ℭ) (kn: val) (ku: option val) trn tru,
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} pctx_plug K (Moved (lty_fold lt)) +:: T in
    Closed [] p → Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
    kn ◁cont{L, I, T'} trn ∈ C → (∀ u, ku = Some u → edt_unwinds t → u ◁cont{L, I, T'} tru ∈ C) →
    dflags_in Fs T ∧ kflags_in Fk T →
    ⊢ typed_body E L I C (p ◁ₗown{n} pctx_plug K lt +:: T)
        (edrop t (pctx_place (PLocal n K) (PEVal p)) kn (of_val <$> ku))
        (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
           (is_Some ku → edt_unwinds t → tru post (y -:: xl) mask π))%type.

  (** The fields of an opened struct, from the field [length 𝔄lb] (the fields before it are
      moved-out, at the types [tyb]). *)
  Definition edrop_fields_stmt (E: elctx) (L: llctx) {𝔄la} (ts: hlist edt 𝔄la)
      (lts: hlist lty 𝔄la) : Prop :=
    ∀ Lay 𝔄lb (tyb: typel 𝔄lb) 𝔄 𝔄l ℭ (_: Sized 𝔄) (K: pctx (structₛ Lay (𝔄lb ++ 𝔄la)) 𝔄)
      (_: PctxOwnedPath K) (_: pctx_xseen K = false) n p (T: tctx 𝔄l) Il ϝ' (C: cctx ℭ) (kn: val) (ku: option val) trn tru,
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} pctx_plug K
      (Moved (struct_ty Lay (tyb h++ hmap (λ _ lt, lty_fold lt) lts))) +:: T in
    Forall (λ 𝔅, Sized 𝔅) 𝔄lb →
    Closed [] p → Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
    kn ◁cont{L, I, T'} trn ∈ C → (∀ u, ku = Some u → edts_unwinds ts → u ◁cont{L, I, T'} tru ∈ C) →
    dflags_in Fs T ∧ kflags_in Fk T →
    ⊢ typed_body E L I C
        (p ◁ₗown{n} pctx_plug K (StructLty Lay (hmap (λ _ ty, Moved ty) tyb h++ lts)) +:: T)
        (edrop_fields Lay (pctx_place (PLocal n K) (PEVal p)) 𝔄lb ts kn (of_val <$> ku))
        (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
           (is_Some ku → edts_unwinds ts → tru post (y -:: xl) mask π))%type.

  Local Lemma pctx_vptr_own_closed {𝔅 𝔄} (K: pctx 𝔅 𝔄) n p :
    pctx_pclosed K → Closed [] p → Closed [] (pctx_vptr (PLocal n K) p).
  Proof. intros. by apply pctx_vptr_closed. Qed.

  Local Lemma pe_closed_own {𝔅 𝔄} (K: pctx 𝔅 𝔄) n p :
    pctx_pclosed K → Closed [] p → pe_closed [] (pctx_place (PLocal n K) (PEVal p)).
  Proof. intros. apply pctx_place_closed. by split. Qed.

  (** A rule for an owned place of the context: the paths of the slice steps of its context
      are closed (from its well-formedness). *)
  Lemma typed_body_oplace_pclosed {𝔅 𝔄 𝔄l ℭ} E L I (C: cctx ℭ) p n (K: pctx 𝔅 𝔄) (lt: lty 𝔅)
      (T: tctx 𝔄l) e tr :
    (pctx_pclosed K → ⊢ typed_body E L I C (p ◁ₗown{n} pctx_plug K lt +:: T) e tr) →
    ⊢ typed_body E L I C (p ◁ₗown{n} pctx_plug K lt +:: T) e tr.
  Proof.
    iIntros (H tid [x xl] mask post iκs) "LFT LCNT TIME PROPH UNIQ E L I C [Hp T] Obs".
    iDestruct "Hp" as (v Hv Hwf) "Hp".
    iApply (H (pctx_pclosed_of_wf (PLocal n K) lt Hwf) with "LFT LCNT TIME PROPH UNIQ E L I C [Hp T] Obs").
    iFrame "T". iExists v. by iFrame.
  Qed.

  (** A dead part: forgotten. *)
  Lemma edrop_dead_stmt E L {𝔄} `{!Sized 𝔄} (lt: lty 𝔄) :
    lty_forget lt → edrop_stmt E L EDead lt.
  Proof.
    intros Hfg 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    rewrite /= /enorm /ejump.
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { apply (type_forget_place_instr (PctxMovable0 := pctx_owned_movable (PLocal n K) _)
          _ _ _ p (PLocal n K) lt Hfg). }
      { eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      { reflexivity. }
      tyexact (type_jump_ctx T' _ [#]). done. }
    intros post [x xl] mask π Hπ. rewrite /trans_upper /=. intros y. by apply Hπ.
  Qed.

  Local Lemma elctx_sat_outlives E L {𝔄} (ty: type 𝔄) κ :
    lctx_lft_incl E L κ (ty_lft ty) → elctx_sat E L (ty_outlives_E ty κ).
  Proof.
    iIntros (H) "L". iDestruct (H with "L") as "#H". iIntros "!> #E".
    rewrite elctx_interp_ty_outlives_E. by iApply "H".
  Qed.

  (** A part dropped by its drop glue: the call of the glue at a droppable borrow of the leaf. *)
  Lemma edrop_static_stmt E L {𝔄} `{!Sized 𝔄} (ty: type 𝔄) d f :
    typed_val f (fn true (edrop_fp d ty) drop_unwind_spec) (f, ()) →
    (if d then True else elctx_sat E L (ty_E ty) ∧ lctx_lft_alive E L (ty_lft ty)) →
    edrop_stmt E L (EStatic d f) (OfTy ty).
  Proof.
    intros Hf Hd 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    tyapply typed_body_impl; last first.
    { iApply (edrop_call_type E L Il ϝ' C p n K (OfTy ty) ty ty d
        (if d then [] else [ty_lft ty]) drop_unwind_spec f T kn ku trn tru
        (λ κ post '-[x], λ mask π, ∀ l, post -[(l, pctx_get K x.1.2); x] mask π)%type).
      - by apply pctx_vptr_own_closed.
      - done.
      - done.
      - destruct d; [constructor|]. constructor; [by destruct Hd|constructor].
      - intros κ. by apply type_borrow_droppable_place_instr.
      - intros κ post x mask π Hb l. apply Hb.
      - done.
      - by intros ?????.
      - intros κ ϝ. destruct d.
        + rewrite /fp_E /edrop_fp /=. apply elctx_sat_lft_incl; [|apply elctx_sat_nil].
          apply lctx_lft_incl_external. set_solver.
        + destruct Hd as [HtyE Hty].
          rewrite /fp_E /edrop_fp /tyl_E /tyl_outlives_E /= ?app_nil_r.
          have Hκ : lctx_lft_incl (map (λ κ', ϝ ⊑ₑ κ') (κ :: L.*1.*1) ++ E) (κ ⊑ₗ [ty_lft ty] :: L)
            κ (ty_lft ty).
          { eapply lctx_lft_incl_local; [by left|by left]. }
          apply elctx_sat_app; [apply elctx_sat_app|].
          * apply (elctx_sat_weaken (ϝ ⊑ₑ κ :: map (λ κ', ϝ ⊑ₑ κ') L.*1.*1)), elctx_sat_cons, HtyE.
          * by apply elctx_sat_outlives.
          * apply elctx_sat_lft_incl; [apply lctx_lft_incl_external; set_solver|].
            apply elctx_sat_outlives. etrans; [|exact Hκ].
            apply lctx_lft_incl_external. set_solver.
      - done.
      - intros u Hu. by apply Hku. }
    intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|]. intros Hs. by apply Hπ.
  Qed.

  (** An opened box: the pointee, then the free of the box (also when the drop of the pointee
      unwinds, in cleanup mode). *)
  Lemma edrop_box_stmt E L {𝔅} `{!Sized 𝔅} fb (t: edt 𝔅) (lt: lty 𝔅) :
    typed_val fb (drop_box_fn_ty (syn_ulm 𝔅)) (fb, ()) → edrop_stmt E L t lt →
    edrop_stmt E L (EOpenBox fb t) (OwnPtrLty (syn_bsize 𝔅) lt).
  Proof.
    intros Hfb IH 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    set r := pctx_place (PLocal n K) (PEVal p).
    have Hr : pe_closed [] r by apply pe_closed_own.
    set K' := pctx_app K (POwn (syn_bsize 𝔅) PHole).
    have ? : PctxOwnedPath K' by apply pctx_owned_app.
    have ? : pctx_xseen K' = false by apply pctx_xseen_app.
    set T'' := λ _: vec val 0, p ◁ₗown{n} pctx_plug K' (Moved (lty_fold lt)) +:: T.
    have HK' : pctx_plug K (OwnPtrLty (syn_bsize 𝔅) lt) = pctx_plug K' lt.
    { by rewrite /K' pctx_plug_app. }
    have Hr' : PEPtr 𝔅 r = pctx_place (PLocal n K') (PEVal p).
    { by rewrite /r /K' -/(pctx_app (PLocal n K) _) pctx_place_app. }
    (* The free of the box, at the borrow of the box with its dropped pointee. *)
    have Hcall : ∀ (C': cctx ℭ) (kn': val) (ku': option val) trn' tru',
      kn' ◁cont{L, I, T'} trn' ∈ C' → (∀ u, ku' = Some u → u ◁cont{L, I, T'} tru' ∈ C') →
      ⊢ typed_body E L I C' (T'' [#]) (edrop_call fb r kn' (of_val <$> ku'))
          (λ post '(_ -:: xl), λ mask π, ∀ y, trn' post (y -:: xl) mask π ∧
             (is_Some ku' → tru' post (y -:: xl) mask π))%type.
    { intros C' kn' ku' trn' tru' Hkn' Hku'. rewrite /T'' /K' pctx_plug_app /=.
      iApply (edrop_call_type E L Il ϝ' C' p n K (OwnPtrLty (syn_bsize 𝔅) (Moved (lty_fold lt)))
        (box_ty (uninit (syn_ulm 𝔅))) (own_ty (syn_bsize 𝔅) (lty_fold lt)) false []
        (drop_box_spec (syn_ulm 𝔅)) fb T kn' ku' trn' tru'
        (λ κ post '-[x], λ mask π, ∀ y, post -[y; x] mask π)%type).
      - by apply pctx_vptr_own_closed.
      - done.
      - done.
      - constructor.
      - intros κ. by apply type_borrow_droppable_box_instr.
      - by intros κ post x mask π Hb.
      - done.
      - by intros ?? [? []] ??.
      - intros κ ϝ. rewrite /fp_E /edrop_fp /tyl_E /tyl_outlives_E /= ?app_nil_r.
        apply elctx_sat_lft_incl; [|apply elctx_sat_nil].
        apply lctx_lft_incl_external. set_solver.
      - done.
      - done. }
    have Hckn : Closed [] (edrop_call fb r kn (of_val <$> ku)).
    { apply edrop_call_closed; [done|apply is_closed_of_val|]. intros u Hu.
      destruct ku; simplify_eq/=. apply is_closed_of_val. }
    iApply (type_cont_val [] (edrop_call fb r kn (of_val <$> ku)) T''
      (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
        (is_Some ku → tru post (y -:: xl) mask π))%type L I); last first.
    { iIntros (vl). inv_vec vl. rewrite /subst_v /=. iApply Hcall; [done|].
      intros u Hu. apply Hku; [done|done]. }
    cbn [edrop]. rewrite HK' Hr'.
    destruct ku as [u|].
    - have Hcku : Closed [] (edrop_call fb r u None).
      { apply edrop_call_closed; [done|apply is_closed_of_val|done]. }
      iApply (type_cont_val [] (edrop_call fb r u None) T''
        (λ post '(_ -:: xl), λ mask π, ∀ y, tru post (y -:: xl) mask π)%type L I); last first.
      { iIntros (vl). inv_vec vl. rewrite /subst_v /=.
        tyapply typed_body_impl; last first.
        { iApply (Hcall _ u None tru tru); [|done]. apply elem_of_list_further. by apply Hku. }
        intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|]. by intros []. }
      tyapply typed_body_impl; last first.
      { iApply (IH 𝔄r 𝔄l ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ (RecV BAnon [] (edrop_call fb r (of_val kn) (Some (of_val u))))
          (Some (RecV BAnon [] (edrop_call fb r u None)))); [done|done| | |done].
        - by apply elem_of_list_further, elem_of_list_here.
        - intros u' [= <-] _. by apply elem_of_list_here. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split.
      + intros y'. split; [apply Hπ|]. intros _. by apply Hπ.
      + intros _ _ y'. by apply Hπ.
    - tyapply typed_body_impl; last first.
      { iApply (IH 𝔄r 𝔄l ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ (RecV BAnon [] (edrop_call fb r (of_val kn) None))
          None _ (λ _ _ _ _, True%type)); [done|done| | |done].
        - by apply elem_of_list_here.
        - done. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [|by intros []]. intros y'. split; [apply Hπ|].
      by intros [].
  Qed.

  (** The continuation after the drop of the payload at variant [i]: the sum node is
      forgotten ([enorm]), then [k]. *)
  Local Lemma edrop_sum_norm_type {𝔄 𝔄l ℭ 𝔅l} `{!Sized 𝔄} E L I (C: cctx ℭ) p n EL
      (tyl: typel 𝔅l) i w (K: pctx (enumₛ EL 𝔅l) 𝔄) `{!PctxOwnedPath K} `{!PctxMoveNoCell (PLocal n K)}
      (ty: type (𝔅l !!ₗ i))
      (T: tctx 𝔄l) (k: val) tr :
    Sized (𝔅l !!ₗ i) →
    k ◁cont{L, I, λ _: vec val 0, p ◁ₗown{n} pctx_plug K
      (Moved (enum_ty EL (hlist_set tyl i ty))) +:: T} tr ∈ C →
    ⊢ typed_body E L I C
        (p ◁ₗown{n} pctx_plug (pctx_app K (PSum EL tyl i w PHole)) (Moved ty) +:: T)
        (enorm (ejump k)) (λ post '(_ -:: xl), λ mask π, ∀ y, tr post (y -:: xl) mask π)%type.
  Proof.
    intros Hs Hk. rewrite pctx_plug_app /enorm /ejump /=.
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { apply (type_forget_place_instr (PctxMovable0 := pctx_owned_movable (PLocal n K) _)
          _ _ _ p (PLocal n K) (SumLty EL tyl i (Moved ty))). split; [|done]. apply Hs. }
      { eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      { reflexivity. }
      tyexact (type_jump_ctx (λ _: vec val 0, p ◁ₗown{n} pctx_plug K
        (Moved (enum_ty EL (hlist_set tyl i ty))) +:: T) _ [#]). done. }
    intros post [x xl] mask π Hπ. rewrite /trans_upper /=. intros y. by apply Hπ.
  Qed.

  (** An enum of a known variant: its payload, then the sum node is forgotten. *)
  Lemma edrop_variant_stmt E L {EL 𝔄l} (tyl: typel 𝔄l) i (w: ~~ (𝔄l !!ₗ i)) t lt :
    edt_okk E L Fs Fk t lt → edrop_stmt E L t lt →
    edrop_stmt E L (EVariant (EL:=EL) i t) (SumLty EL tyl i lt).
  Proof.
    intros Hok IH 𝔄r 𝔄l' ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    have ? := edt_ok_sized _ _ _ _ _ _ Hok.
    set r := pctx_place (PLocal n K) (PEVal p).
    set K' := pctx_app K (PSum EL tyl i w PHole).
    have ? : PctxOwnedPath K' by apply pctx_owned_app.
    have ? : pctx_xseen K' = false by apply pctx_xseen_app.
    set T'' := λ _: vec val 0, p ◁ₗown{n} pctx_plug K' (Moved (lty_fold lt)) +:: T.
    have HK' : pctx_plug K (SumLty EL tyl i lt) = pctx_plug K' lt by rewrite /K' pctx_plug_app.
    have Hr' : PEField (enum_offset EL 𝔄l i) MKThin (PEDowncast i r) = pctx_place (PLocal n K') (PEVal p).
    { by rewrite /r /K' -/(pctx_app (PLocal n K) _) pctx_place_app. }
    have Hcn : Closed [] (enorm (ejump kn)) by apply enorm_jump_closed, is_closed_of_val.
    iApply (type_cont_val [] (enorm (ejump kn)) T''
      (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π)%type L I); last first.
    { iIntros (vl). inv_vec vl. rewrite /subst_v /T'' /K' /=.
      by iApply (edrop_sum_norm_type E L I C p n EL tyl i w K (lty_fold lt) T kn trn). }
    cbn [edrop]. rewrite HK' Hr'.
    destruct ku as [u|].
    - have Hcu : Closed [] (enorm (ejump u)) by apply enorm_jump_closed, is_closed_of_val.
      destruct (edt_unwinds t) eqn:Hu; last first.
      { tyapply typed_body_impl; last first.
        { iApply (IH 𝔄r 𝔄l' ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ (RecV BAnon [] (enorm (ejump kn)))
            (Some (RecV BAnon [] (enorm (ejump u)))) _ (λ _ _ _ _, True%type)); [done|done| | |done].
          - by apply elem_of_list_here.
          - intros u' _ Hf. by rewrite Hu in Hf. }
        intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [|done].
        intros y'. apply Hπ. }
      iApply (type_cont_val [] (enorm (ejump u)) T''
        (λ post '(_ -:: xl), λ mask π, ∀ y, tru post (y -:: xl) mask π)%type L I); last first.
      { iIntros (vl). inv_vec vl. rewrite /subst_v /T'' /K' /=.
        iApply (edrop_sum_norm_type E L I _ p n EL tyl i w K (lty_fold lt) T u tru).
        apply elem_of_list_further, (Hku u); [done|]. by rewrite /= Hu. }
      tyapply typed_body_impl; last first.
      { iApply (IH 𝔄r 𝔄l' ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ (RecV BAnon [] (enorm (ejump kn)))
          (Some (RecV BAnon [] (enorm (ejump u))))); [done|done| | |done].
        - by apply elem_of_list_further, elem_of_list_here.
        - intros u' [= <-] _. by apply elem_of_list_here. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split.
      + intros y'. apply Hπ.
      + intros _ Hu' y'. by apply Hπ.
    - tyapply typed_body_impl; last first.
      { iApply (IH 𝔄r 𝔄l' ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ (RecV BAnon [] (enorm (ejump kn)))
          None _ (λ _ _ _ _, True%type)); [done|done| | |done].
        - by apply elem_of_list_here.
        - done. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [|by intros []].
      intros y'. apply Hπ.
  Qed.

  Local Lemma big_sepN_intro n (Φ: fin n → iProp Σ) : (∀ i, ⊢ Φ i) → ⊢ [∗ nat] i < n, Φ i.
  Proof.
    induction n as [|n IH]; intros H; [done|]. simpl. iSplitL ""; [iApply H|].
    iApply IH. intros i. iApply H.
  Qed.

  (** A tree that lines up with a leaf is at a sized type. *)
  Lemma edt_okk_ofty_sized E L {𝔄} (t: edt 𝔄) (lt: lty 𝔄) :
    edt_okk E L Fs Fk t lt → (if lt is OfTy _ then True else False) → Sized 𝔄.
  Proof. destruct 1; done. Qed.

  (** An opened enum: a switch on the variant; each branch drops the payload of its variant,
      as an enum of a known variant ([edrop_variant_stmt]). *)
  Lemma edrop_enum_stmt E L {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) (ws: plist (~~) 𝔄l) :
    (∀ i, edt_okk E L Fs Fk (ts +!! i) (OfTy (tyl +!! i))) →
    (∀ i, edrop_stmt E L (ts +!! i) (OfTy (tyl +!! i))) →
    edrop_stmt E L (EOpenEnum (EL:=EL) ts) (OfTy (enum_ty EL tyl)).
  Proof.
    intros Hok IH 𝔄r 𝔄l' ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    have ? : TCForall Sized 𝔄l.
    { apply TCForall_Forall, Forall_llookup_2=> i. by apply (edt_okk_ofty_sized E L _ _ (Hok i)). }
    apply typed_body_oplace_pclosed=> HcK.
    set r := pctx_place (PLocal n K) (PEVal p).
    rewrite edrop_enum_eq.
    set tr := (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
      (is_Some ku → edts_unwinds ts → tru post (y -:: xl) mask π))%type.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_deep E L I C p (PLocal n K) tyl T _
        (edrop_branches EL 𝔄l r (of_val kn) (of_val <$> ku) 0 ts) (pbyidx (λ _, tr)));
        [done|apply lctx_lft_alive_alft_owned, pctx_owned_path|].
      iApply big_sepN_intro. intros i.
      rewrite edrop_branches_lookup pbyidx_plookup /=.
      tyapply typed_body_impl; last first.
      { iApply (edrop_variant_stmt E L tyl i (ws -!! i) (ts +!! i) (OfTy (tyl +!! i)) (Hok i) (IH i)
          𝔄r 𝔄l' ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru); [done|done| | |done].
        - by rewrite /= hlist_set_hlookup.
        - intros u Hu Hun. rewrite /= hlist_set_hlookup. apply Hku; [done|].
          rewrite edt_unwinds_enum. by apply (edts_unwinds_lookup ts i). }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|].
      intros Hs Hun. apply Hπ; [done|]. by apply (edts_unwinds_lookup ts i). }
    intros post [x xl] mask π Hπ. simpl in Hπ |- *.
    destruct (to_xsum _) as [i a]. rewrite pbyidx_plookup /tr /=. intros y. split; [apply Hπ|].
    intros Hs Hun. apply Hπ; [done|]. move: Hun. by rewrite -(edt_unwinds_enum EL).
  Qed.

  (** An enum at any variant: a switch on the variant of its value
      ([type_case_vplace_sumany_deep]); each branch drops the payload of its variant, as an enum of
      a known variant. *)
  Lemma edrop_enum_any_stmt E L {EL 𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l)
      (ws: plist (~~) 𝔄l) :
    sumany_discr EL lts → (∀ i, edt_okk E L Fs Fk (ts +!! i) (lts +!! i)) →
    (∀ i, edrop_stmt E L (ts +!! i) (lts +!! i)) →
    edrop_stmt E L (EOpenEnum (EL:=EL) ts) (SumAnyLty EL lts).
  Proof.
    intros Hd Hok IH 𝔄r 𝔄l' ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxNoExclBlockedUnderUnion (PLocal n K) (hcmap (λ _ lt, lty_excl lt) lts) by rewrite /PctxNoExclBlockedUnderUnion /= Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    set r := pctx_place (PLocal n K) (PEVal p).
    rewrite edrop_enum_eq.
    set tr := (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
      (is_Some ku → edts_unwinds ts → tru post (y -:: xl) mask π))%type.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_sumany_deep E L I C p (PLocal n K) lts T _
        (edrop_branches EL 𝔄l r (of_val kn) (of_val <$> ku) 0 ts) (pbyidx (λ _, tr)));
        [done|done|apply lctx_lft_alive_alft_owned, pctx_owned_path|].
      iApply big_sepN_intro. intros i.
      rewrite edrop_branches_lookup pbyidx_plookup /=.
      tyapply typed_body_impl; last first.
      { iApply (edrop_variant_stmt E L (sumany_tyl lts) i (ws -!! i) (ts +!! i) (lts +!! i) (Hok i)
          (IH i) 𝔄r 𝔄l' ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru); [done|done| | |done].
        - by rewrite lty_fold_sumany_sum.
        - intros u Hu Hun. rewrite lty_fold_sumany_sum. apply Hku; [done|].
          rewrite edt_unwinds_enum. by apply (edts_unwinds_lookup ts i). }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|].
      intros Hs Hun. apply Hπ; [done|]. by apply (edts_unwinds_lookup ts i). }
    intros post [x xl] mask π Hπ. simpl in Hπ |- *.
    destruct (to_xsum _) as [i a]. rewrite pbyidx_plookup /tr /=. intros y. split; [apply Hπ|].
    intros Hs Hun. apply Hπ; [done|]. move: Hun. by rewrite -(edt_unwinds_enum EL).
  Qed.

  (** An opened enum at a known variant [i]: the switch on the variant takes branch [i]
      ([type_case_vplace_sum_deep]), which drops the payload as an enum of a known variant
      ([edrop_variant_stmt]). *)
  Lemma edrop_enum_known_stmt E L {EL 𝔄l} (ts: hlist edt 𝔄l) (tyl: typel 𝔄l) i
      (w: ~~ (𝔄l !!ₗ i)) (lt: lty (𝔄l !!ₗ i)) :
    discr_rest EL 𝔄l i ∨ lty_forget lt → edt_okk E L Fs Fk (ts +!! i) lt →
    edrop_stmt E L (ts +!! i) lt →
    edrop_stmt E L (EOpenEnum (EL:=EL) ts) (SumLty EL tyl i lt).
  Proof.
    intros Hd Hok IH 𝔄r 𝔄l' ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    set r := pctx_place (PLocal n K) (PEVal p).
    rewrite edrop_enum_eq.
    tyapply typed_body_impl; last first.
    { iApply (type_case_vplace_sum_deep E L I C p (PLocal n K) tyl i lt T _
        (edrop_branches EL 𝔄l r (of_val kn) (of_val <$> ku) 0 ts));
        [done|done|apply lctx_lft_alive_alft_owned, pctx_owned_path|].
      rewrite edrop_branches_lookup /=.
      iApply (edrop_variant_stmt E L tyl i w (ts +!! i) lt Hok IH
        𝔄r 𝔄l' ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru); [done|done|done| |done].
      intros u Hu Hun. apply Hku; [done|].
      rewrite edt_unwinds_enum. by apply (edts_unwinds_lookup ts i). }
    intros post [x xl] mask π Hπ. rewrite edt_unwinds_enum in Hπ. simpl in Hπ |- *.
    intros y. split; [apply Hπ|].
    intros Hs Hun. apply Hπ; [done|]. by apply (edts_unwinds_lookup ts i).
  Qed.

  (** ** The fields of an opened struct *)

  Local Lemma typed_body_expr_eq {𝔄l 𝔅} E L I (C: cctx 𝔅) (T: tctx 𝔄l) e e' tr :
    e = e' → typed_body E L I C T e' tr -∗ typed_body E L I C T e tr.
  Proof. by iIntros (->) "$". Qed.

  Local Lemma hmap_fold_moved {𝔄l} (tyl: typel 𝔄l) :
    hmap (λ _ lt, lty_fold lt) (hmap (λ _ ty, Moved ty) tyl) = tyl.
  Proof. induction tyl as [|??? tyl IH]; [done|]. by rewrite /= IH. Qed.

  Local Lemma ltys_forget_moved {𝔄l} (tyl: typel 𝔄l) :
    Forall (λ 𝔅, Sized 𝔅) 𝔄l → ltys_forget (hmap (λ _ ty, Moved ty) tyl h++ +[]).
  Proof.
    induction tyl as [|𝔅 𝔄l ty tyl IH]; [done|]. intros Hs. apply Forall_cons in Hs as [Hs1 Hs2].
    split; [apply Hs1|]. split; [done|]. by apply IH.
  Qed.

  (** The last field: the struct node, whose fields are moved-out, is forgotten. *)
  Lemma edrop_fields_nil_stmt E L : edrop_fields_stmt E L +[] +[].
  Proof.
    intros Lay 𝔄lb tyb 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hs Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    rewrite /= /enorm /ejump.
    have Hf : lty_fold (StructLty Lay (hmap (λ _ ty, Moved ty) tyb h++ +[])) =
      struct_ty Lay (tyb h++ hmap (λ _ lt, lty_fold lt) +[]).
    { by rewrite /= hmap_app hmap_fold_moved. }
    tyapply typed_body_impl; last first.
    { tyapply type_seq.
      { apply (type_forget_place_instr (PctxMovable0 := pctx_owned_movable (PLocal n K) _)
          _ _ _ p (PLocal n K) (StructLty Lay (hmap (λ _ ty, Moved ty) tyb h++ +[]))).
        apply lty_forget_struct. split; [done|]. by apply ltys_forget_moved. }
      { eapply tctx_extract_ctx_elt; [apply tctx_extract_elt_here_exact|apply tctx_extract_ctx_nil]. }
      { reflexivity. }
      rewrite Hf /=. tyexact (type_jump_ctx T' _ [#]). done. }
    intros post [x xl] mask π Hπ. rewrite /trans_upper /=. intros y. by apply Hπ.
  Qed.

  Local Lemma pctx_plug_rew {𝔄 X Y} Lay (H: X = Y) (K: pctx (structₛ Lay X) 𝔄)
      (lt: lty (structₛ Lay Y)) :
    pctx_plug (rew [λ Z, pctx (structₛ Lay Z) 𝔄] H in K) lt =
      pctx_plug K (rew <- [λ Z, lty (structₛ Lay Z)] H in lt).
  Proof. by destruct H. Qed.

  Local Lemma pctx_place_rew {𝔄 X Y} Lay (H: X = Y) (K: pctx (structₛ Lay X) 𝔄) r :
    pctx_place (rew [λ Z, pctx (structₛ Lay Z) 𝔄] H in K) r = pctx_place K r.
  Proof. by destruct H. Qed.

  Local Lemma pctx_owned_rew {𝔄 X Y} Lay (H: X = Y) (K: pctx (structₛ Lay X) 𝔄) :
    PctxOwnedPath K → PctxOwnedPath (rew [λ Z, pctx (structₛ Lay Z) 𝔄] H in K).
  Proof. by destruct H. Qed.

  Local Lemma pctx_xseen_rew {𝔄 X Y} Lay (H: X = Y) (K: pctx (structₛ Lay X) 𝔄) :
    pctx_xseen K = false → pctx_xseen (rew [λ Z, pctx (structₛ Lay Z) 𝔄] H in K) = false.
  Proof. by destruct H. Qed.

  Local Lemma lty_struct_rew {X Y} Lay (H: X = Y) (lts: hlist lty Y) :
    rew <- [λ Z, lty (structₛ Lay Z)] H in StructLty Lay lts =
      StructLty Lay (rew <- [hlist lty] H in lts).
  Proof. by destruct H. Qed.

  Local Lemma moved_struct_rew {X Y} Lay (H: X = Y) (tyl: typel Y) :
    rew <- [λ Z, lty (structₛ Lay Z)] H in Moved (struct_ty Lay tyl) =
      Moved (struct_ty Lay (rew <- [hlist type] H in tyl)).
  Proof. by destruct H. Qed.

  Local Lemma hcons_rew {F: syn_type → Type} {X Yl Yl'} (H: Yl = Yl') (x: F X) (b: hlist F Yl') :
    rew <- [hlist F] (f_equal (cons X) H) in (x +:: b) = x +:: rew <- [hlist F] H in b.
  Proof. by destruct H. Qed.

  Local Lemma happ_snoc_rew {F: syn_type → Type} {Xl X Yl} (H: Xl ++ X :: Yl = lsnoc Xl X ++ Yl)
      (a: hlist F Xl) (x: F X) (b: hlist F Yl) :
    rew <- [hlist F] H in ((a h++ +[x]) h++ b) = a h++ x +:: b.
  Proof.
    induction a as [|X0 Xl a0 a IH] in H |- *.
    - by rewrite (Eqdep_dec.UIP_dec (λ x y, decide (x = y)) H eq_refl).
    - have H' : Xl ++ X :: Yl = lsnoc Xl X ++ Yl := f_equal tail H.
      rewrite (Eqdep_dec.UIP_dec (λ x y, decide (x = y)) H (f_equal (cons X0) H')) /= hcons_rew.
      by rewrite IH.
  Qed.

  (** A field: its subtree, then the next fields; when its drop unwinds, the next fields in
      cleanup mode. *)
  Lemma edrop_fields_cons_stmt E L {𝔅 𝔄la} (t: edt 𝔅) (ts: hlist edt 𝔄la) lt lts :
    edt_okk E L Fs Fk t lt → edrop_stmt E L t lt → edrop_fields_stmt E L ts lts →
    edrop_fields_stmt E L (t +:: ts) (lt +:: lts).
  Proof.
    intros Hok IHt IHts Lay 𝔄lb tyb 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hs Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    have ? := edt_ok_sized _ _ _ _ _ _ Hok.
    set r := pctx_place (PLocal n K) (PEVal p).
    set Kf := pctx_app K (GPField Lay false (hmap (λ _ ty, Moved ty) tyb) PHole lts).
    have ? : PctxOwnedPath Kf by apply pctx_owned_app.
    have ? : pctx_xseen Kf = false by apply pctx_xseen_app.
    set Hassoc : 𝔄lb ++ 𝔅 :: 𝔄la = lsnoc 𝔄lb 𝔅 ++ 𝔄la := app_assoc 𝔄lb [𝔅] 𝔄la.
    set K' := rew [λ Z, pctx (structₛ Lay Z) 𝔄r] Hassoc in K.
    have ? : PctxOwnedPath K' by apply pctx_owned_rew.
    have ? : pctx_xseen K' = false by apply pctx_xseen_rew.
    set tyb' : typel (lsnoc 𝔄lb 𝔅) := tyb h++ +[lty_fold lt].
    have Hs' : Forall (λ 𝔅, Sized 𝔅) (lsnoc 𝔄lb 𝔅) by apply Forall_app; split; [|constructor].
    set Tf := λ _: vec val 0, p ◁ₗown{n} pctx_plug Kf (Moved (lty_fold lt)) +:: T.
    (* The contexts of the next fields. *)
    have E1 : pctx_plug Kf (Moved (lty_fold lt)) =
      pctx_plug K' (StructLty Lay (hmap (λ _ ty, Moved ty) tyb' h++ lts)).
    { rewrite /Kf /K' pctx_plug_app pctx_plug_rew lty_struct_rew /tyb' hmap_app /=.
      by rewrite (happ_snoc_rew (F:=lty)). }
    have E2 : pctx_plug K (Moved (struct_ty Lay (tyb h++ hmap (λ _ lt, lty_fold lt) (lt +:: lts)))) =
      pctx_plug K' (Moved (struct_ty Lay (tyb' h++ hmap (λ _ lt, lty_fold lt) lts))).
    { by rewrite /K' pctx_plug_rew moved_struct_rew /tyb' (happ_snoc_rew (F:=type)). }
    have E3 : pctx_place (PLocal n K') (PEVal p) = r.
    { by rewrite /r /= pctx_place_rew. }
    have Hr : pe_closed [] r by apply pe_closed_own.
    have Hcn : Closed [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts kn (of_val <$> ku)).
    { apply edrop_fields_closed; [done|apply is_closed_of_val|].
      intros u Hu. destruct ku; simplify_eq/=. apply is_closed_of_val. }
    iApply (type_cont_val [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts kn (of_val <$> ku)) Tf
      (λ post '(_ -:: xl), λ mask π, ∀ y, trn post (y -:: xl) mask π ∧
        (is_Some ku → edts_unwinds ts → tru post (y -:: xl) mask π))%type L I); last first.
    { iIntros (vl). inv_vec vl. rewrite /subst_v /Tf /=. rewrite E1.
      tyapply (typed_body_expr_eq _ _ _ _ _ _
        (edrop_fields Lay (pctx_place (PLocal n K') (PEVal p)) (lsnoc 𝔄lb 𝔅) ts kn (of_val <$> ku)));
        [by rewrite E3|].
      iApply (IHts Lay (lsnoc 𝔄lb 𝔅) tyb' 𝔄r 𝔄l ℭ _ K' _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru).
      - done.
      - done.
      - done.
      - by rewrite -E2.
      - intros u Hu Hun. rewrite -E2. apply Hku; [done|]. by apply edts_unwinds_cons_r.
      - done. }
    cbn [edrop_fields].
    rewrite (_: PEField (struct_goffset Lay false (𝔄lb ++ 𝔅 :: 𝔄la) PMThin (length 𝔄lb)) MKThin r =
      pctx_place (PLocal n Kf) (PEVal p)); [|by rewrite /r /Kf -/(pctx_app (PLocal n K) _) pctx_place_app].
    rewrite (_: pctx_plug K (StructLty Lay (hmap (λ _ ty, Moved ty) tyb h++ lt +:: lts)) =
      pctx_plug Kf lt); [|by rewrite /Kf pctx_plug_app].
    destruct ku as [u|]; last first.
    { tyapply typed_body_impl; last first.
      { iApply (IHt 𝔄r 𝔄l ℭ _ Kf _ ltac:(assumption) n p T Il ϝ' _
          (RecV BAnon [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts kn None))
          None _ (λ _ _ _ _, True%type)); [done|done| | |done].
        - by apply elem_of_list_here.
        - done. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [|by intros []].
      intros y'. split; [apply Hπ|]. by intros []. }
    have Hcu : Closed [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts u None).
    { apply edrop_fields_closed; [done|apply is_closed_of_val|done]. }
    destruct (edt_unwinds t) eqn:Hun; last first.
    { tyapply typed_body_impl; last first.
      { iApply (IHt 𝔄r 𝔄l ℭ _ Kf _ ltac:(assumption) n p T Il ϝ' _
          (RecV BAnon [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts kn (Some (of_val u))))
          (Some (RecV BAnon [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts u None)))
          _ (λ _ _ _ _, True%type)); [done|done| | |done].
        - by apply elem_of_list_here.
        - intros u' _ Hf. by rewrite Hun in Hf. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [|done].
      intros y'. split; [apply Hπ|]. intros Hsome Hts. apply Hπ; [done|]. by apply edts_unwinds_cons_r. }
    (* The cleanup continuation of the next fields. *)
    iApply (type_cont_val [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts u None) Tf
      (λ post '(_ -:: xl), λ mask π, ∀ y, tru post (y -:: xl) mask π)%type L I); last first.
    { iIntros (vl). inv_vec vl. rewrite /subst_v /Tf /=. rewrite E1.
      tyapply (typed_body_expr_eq _ _ _ _ _ _
        (edrop_fields Lay (pctx_place (PLocal n K') (PEVal p)) (lsnoc 𝔄lb 𝔅) ts u None));
        [by rewrite E3|].
      tyapply typed_body_impl; last first.
      { iApply (IHts Lay (lsnoc 𝔄lb 𝔅) tyb' 𝔄r 𝔄l ℭ _ K' _ ltac:(assumption) n p T Il ϝ' _ u None tru
          (λ _ _ _ _, True%type)).
        - done.
        - done.
        - done.
        - rewrite -E2. apply elem_of_list_further, Hku; [done|]. apply edts_unwinds_cons_l. by rewrite Hun.
        - done.
        - done. }
      intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|]. by intros []. }
    tyapply typed_body_impl; last first.
    { iApply (IHt 𝔄r 𝔄l ℭ _ Kf _ ltac:(assumption) n p T Il ϝ' _
        (RecV BAnon [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts kn (Some (of_val u))))
        (Some (RecV BAnon [] (edrop_fields Lay r (lsnoc 𝔄lb 𝔅) ts u None)))); [done|done| | |done].
      - by apply elem_of_list_further, elem_of_list_here.
      - intros u' [= <-] _. by apply elem_of_list_here. }
    intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split.
    - intros y'. split; [apply Hπ|]. intros Hsome Hts. apply Hπ; [done|]. by apply edts_unwinds_cons_r.
    - intros _ _ y'. apply Hπ; [done|]. apply edts_unwinds_cons_l. by rewrite Hun.
  Qed.

  (** An opened struct: its fields in order. *)
  Lemma edrop_struct_stmt E L Lay {𝔄l} (ts: hlist edt 𝔄l) (lts: hlist lty 𝔄l) :
    edrop_fields_stmt E L ts lts → edrop_stmt E L (EOpenStruct (L:=Lay) ts) (StructLty Lay lts).
  Proof.
    intros IH 𝔄r 𝔄l' ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    rewrite edrop_struct_eq.
    tyapply typed_body_impl; last first.
    { iApply (IH Lay [] +[] 𝔄r 𝔄l' ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru); [done|done|done|done| |done].
      intros u Hu Hun. apply Hku; [done|]. by rewrite edt_unwinds_struct. }
    intros post [x xl] mask π Hπ. rewrite edt_unwinds_struct in Hπ. done.
  Qed.

  (** A conditional drop: the branch on the flag ([wp_if_dflag]); if it is set, the
      maybe-moved leaf is the initialized leaf, dropped along [t]; otherwise it is moved-out
      ([oplace_maybe_moved_elim]). The flag stays linked. *)
  Lemma edrop_cond_stmt E L {𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
    (f, φ) ∈ Fs → edrop_stmt E L t (OfTy ty) → edrop_stmt E L (ECond f t) (MaybeMoved φ ty).
  Proof.
    intros Hin IH 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    have ? : PctxUExcl K := pctx_xseen_uexcl K Hxs.
    have ? : PctxMoveNoCell (PLocal n K) by rewrite /PctxMoveNoCell /= Hxs.
    apply typed_body_oplace_pclosed=> HcK.
    cbn [edrop]. have HF := proj1 (Forall_forall _ _) (proj1 HFs) _ Hin. simpl in HF.
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [P T] Obs".
    iDestruct (HF with "T") as (xf) "[F W]".
    iApply (wp_if_dflag with "LFT LCNT TIME PROPH UNIQ E L F"). iIntros "L F".
    iMod (oplace_maybe_moved_elim with "F P") as "[F P]".
    iDestruct ("W" with "[F]") as "T".
    { iApply (tctx_elt_dflag_weaken with "F"); by [right|left]. }
    destruct (dflag_val xf).
    - iApply (IH 𝔄r 𝔄l ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru $! tid (x -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L I C [$P $T] Obs"); done.
    - iApply (type_jump_ctx T' kn [] [#] $! tid (x -:: xl) with "LFT LCNT TIME PROPH UNIQ E L I C [P T]");
        [done| |].
      + unfold T'. iSplitL "P"; [iExact "P"|iExact "T"].
      + iApply (proph_obs_impl with "Obs"). intros π Hπ. apply (Hπ x).
  Qed.

  (** A conditional drop at a flag known to be [true]: the branch on the flag drops the place
      along [t]. The flag stays known. *)
  Lemma edrop_cond_known_true_stmt E L {𝔄} (f: val) φ (t: edt 𝔄) (lt: lty 𝔄) :
    (f, φ, true) ∈ Fk → edrop_stmt E L t lt → edrop_stmt E L (ECond f t) lt.
  Proof.
    intros Hin IH 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    cbn [edrop]. have HF := proj1 (Forall_forall _ _) (proj2 HFs) _ Hin. simpl in HF.
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [P T] Obs".
    iDestruct (HF with "T") as (xf) "[F W]".
    iDestruct (tctx_elt_dflag with "F") as "(Fo & Tok & %Hx)".
    iAssert (tctx_elt_interp tid (of_val f ◁ᵇ{φ} true) xf) with "[Fo Tok]" as "F".
    { rewrite tctx_elt_dflag. by iFrame. }
    iApply (wp_if_dflag with "LFT LCNT TIME PROPH UNIQ E L F"). rewrite Hx. iIntros "L F".
    iDestruct ("W" with "F") as "T".
    iApply (IH 𝔄r 𝔄l ℭ _ K _ ltac:(assumption) n p T Il ϝ' C kn ku trn tru $! tid (x -:: xl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [$P $T] Obs"); done.
  Qed.

  (** A conditional drop at a flag known to be [false]: the branch on the flag jumps to [kn];
      the place is moved-out. The flag stays known. *)
  Lemma edrop_cond_known_false_stmt E L {𝔄} (f: val) φ (t: edt 𝔄) (ty: type 𝔄) :
    (f, φ, false) ∈ Fk → edrop_stmt E L (ECond f t) (Moved ty).
  Proof.
    intros Hin 𝔄r 𝔄l ℭ ? K ? Hxs n p T Il ϝ' C kn ku trn tru I T' Hp HL HI Hkn Hku HFs.
    cbn [edrop]. have HF := proj1 (Forall_forall _ _) (proj2 HFs) _ Hin. simpl in HF.
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C [P T] Obs".
    iDestruct (HF with "T") as (xf) "[F W]".
    iDestruct (tctx_elt_dflag with "F") as "(Fo & Tok & %Hx)".
    iAssert (tctx_elt_interp tid (of_val f ◁ᵇ{φ} false) xf) with "[Fo Tok]" as "F".
    { rewrite tctx_elt_dflag. by iFrame. }
    iApply (wp_if_dflag with "LFT LCNT TIME PROPH UNIQ E L F"). rewrite Hx. iIntros "L F".
    iDestruct ("W" with "F") as "T".
    iApply (type_jump_ctx T' kn [] [#] $! tid (x -:: xl) with "LFT LCNT TIME PROPH UNIQ E L I C [P T]");
      [done| |].
    - unfold T'. iSplitL "P"; [iExact "P"|iExact "T"].
    - iApply (proph_obs_impl with "Obs"). intros π Hπ. apply (Hπ x).
  Qed.

  (** The drop of a subtree that lines up with its place ([edt_okk]). *)
  Lemma edrop_type_gen E L {𝔄} (t: edt 𝔄) lt : edt_okk E L Fs Fk t lt → edrop_stmt E L t lt.
  Proof.
    intros Hok.
    apply (edt_ok_mut E L Fs Fk (λ 𝔄 t lt _, edrop_stmt E L t lt)
      (λ 𝔄l ts lts _, edrop_fields_stmt E L ts lts)); try done; clear 𝔄 t lt Hok.
    - intros. by apply edrop_dead_stmt.
    - intros. by apply edrop_static_stmt.
    - intros. by apply edrop_static_stmt.
    - intros. by apply edrop_struct_stmt.
    - intros. by eapply edrop_enum_stmt.
    - intros. by eapply edrop_enum_any_stmt.
    - intros. by eapply edrop_enum_known_stmt.
    - intros. by apply edrop_variant_stmt.
    - intros 𝔅 ? m fb t lt -> Hfb Hok IH. by apply edrop_box_stmt.
    - intros. by apply edrop_cond_stmt.
    - intros. by eapply edrop_cond_known_true_stmt.
    - intros. by eapply edrop_cond_known_false_stmt.
    - apply edrop_fields_nil_stmt.
    - intros. by apply edrop_fields_cons_stmt.
  Qed.

  (** A rule for the paths of the context: they are closed. *)
  Lemma typed_body_path_closed {𝔄 𝔄l 𝔅} E L I (C: cctx 𝔅) p (Φ: ~~𝔄 → thread_id → val → iProp Σ)
      (T: tctx 𝔄l) e tr :
    (Closed [] p → ⊢ typed_body E L I C (TCtx_sem 𝔄 p Φ +:: T) e tr) →
    ⊢ typed_body E L I C (TCtx_sem 𝔄 p Φ +:: T) e tr.
  Proof.
    iIntros (H tid [x xl] mask post iκs) "LFT LCNT TIME PROPH UNIQ E L I C [Hp T] Obs".
    iDestruct "Hp" as (v Hv) "Hp".
    iApply (H (eval_path_closed _ _ Hv) with "LFT LCNT TIME PROPH UNIQ E L I C [Hp T] Obs").
    iFrame "T". iExists v. by iFrame.
  Qed.
End edrop_typing.

(** ** The elaborated drop *)

(** The drop of the owned place [p] along [t], with the normal continuation [kn] and the unwind
    continuation [ku]. *)
Definition elaborated_drop {𝔄} (t: edt 𝔄) (p: path) (kn ku: val) : expr :=
  edrop t (PEDeref (syn_kind 𝔄) None (PEVal p)) kn (Some (of_val ku)).

Section elaborated_drop.
  Context `{!typeG Σ}.

  (** The elaborated drop of the owned place [p ◁ₗown{n} lt] along a tree that lines up with
      [lt], with the linked drop flags [Fs] and the unlinked flags [Fk] of known values of its
      conditional drops in the context ([dflags], [kflags]): the place ends moved-out at its
      folded type, then [kn]; or (if [t] may unwind) the drop unwinds: the place is moved-out
      as well, then [ku]. The flags stay as they are. *)
  Lemma type_elaborated_drop_known {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n Fs Fk
      (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ kflags Fk h++ T in
    Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
    edt_okk E L Fs Fk t lt →
    kn ◁cont{L, I, T'} trn ∈ C → (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
    ⊢ typed_body E L I C (p ◁ₗown{n} lt +:: dflags Fs h++ kflags Fk h++ T)
        (elaborated_drop t p kn ku)
        (λ post '(_ -:: xl), λ mask π, ∀ y,
           trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
  Proof.
    intros I T' HL HI Hok Hkn Hku. apply typed_body_path_closed=> Hp.
    tyapply typed_body_impl; last first.
    { iApply (edrop_type_gen Fs Fk E L t lt Hok 𝔄 _ ℭ _ PHole _ eq_refl n p
        (dflags Fs h++ kflags Fk h++ T) Il ϝ' C kn (Some ku) trn tru); [done|done|done| |].
      - intros u [= <-]. exact Hku.
      - split; [apply dflags_in_dflags|apply kflags_in_app_ctx, kflags_in_kflags]. }
    intros post [x xl] mask π Hπ. simpl in Hπ |- *. intros y. split; [apply Hπ|].
    intros _. by apply Hπ.
  Qed.

  (** The elaborated drop of the owned place [p ◁ₗown{n} lt] along a tree that lines up with
      [lt], with the linked drop flags [Fs] of its conditional drops in the context ([dflags]):
      the place ends moved-out at its folded type, then [kn]; or (if [t] may unwind) the drop
      unwinds: the place is moved-out as well, then [ku]. The flags stay linked. *)
  Lemma type_elaborated_drop_flags {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n Fs
      (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: dflags Fs h++ T in
    Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
    edt_okf E L Fs t lt →
    kn ◁cont{L, I, T'} trn ∈ C → (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
    ⊢ typed_body E L I C (p ◁ₗown{n} lt +:: dflags Fs h++ T) (elaborated_drop t p kn ku)
        (λ post '(_ -:: xl), λ mask π, ∀ y,
           trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
  Proof. apply (type_elaborated_drop_known E L Il ϝ' C p n Fs []). Qed.

  (** Without drop flags. *)
  Lemma type_elaborated_drop {𝔄 𝔄l ℭ} `{!Sized 𝔄} E L Il ϝ' (C: cctx ℭ) p n
      (lt: lty 𝔄) (t: edt 𝔄) (T: tctx 𝔄l) (kn ku: val) trn tru :
    let I := InvCtx Il ϝ' AtomicClosed in
    let T' := λ _: vec val 0, p ◁ₗown{n} Moved (lty_fold lt) +:: T in
    Forall (lctx_lft_alive E L) L.*1.*1 → lctx_ictx_alive E L I →
    edt_ok E L t lt →
    kn ◁cont{L, I, T'} trn ∈ C → (edt_unwinds t → ku ◁cont{L, I, T'} tru ∈ C) →
    ⊢ typed_body E L I C (p ◁ₗown{n} lt +:: T) (elaborated_drop t p kn ku)
        (λ post '(_ -:: xl), λ mask π, ∀ y,
           trn post (y -:: xl) mask π ∧ (edt_unwinds t → tru post (y -:: xl) mask π))%type.
  Proof. apply (type_elaborated_drop_flags E L Il ϝ' C p n []). Qed.
End elaborated_drop.
