Import EqNotations.
From stdpp Require Import strings.
From iris.algebra Require Import auth cmra functions gmap csum frac agree excl.
From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From iris.base_logic.lib Require Import fancy_updates.
From lrust.util Require Import basic vector discrete_fun fancy_lists update.
From lrust.prophecy Require Export syn_type.
From guarding Require Import factoring_props own_and guard own_and_own_sep.
From guarding.internal Require Import auth_frag_util.

(** * Basic Notions *)

Implicit Type (ξ ζ: proph_var) (ξl ζl: list proph_var) (π: proph_asn).

(** * Prophecy Dependency *)

Local Definition proph_asn_eqv ξl π π' := ∀ξ, ξ ∈ ξl → π ξ = π' ξ.
Local Notation "π .≡{ ξl }≡ π'" := (proph_asn_eqv ξl π π')
  (at level 70, format "π  .≡{ ξl }≡  π'").

Definition proph_dep {A} (vπ: proph A) (ξl: list proph_var) :=
  ∀π π', π .≡{ξl}≡ π' → vπ π = vπ π'.
Notation "vπ ./ ξl" := (proph_dep vπ ξl) (at level 70, format "vπ  ./  ξl").
 

(** ** Lemmas *)

Lemma proph_dep_one ξ : (.$ ξ) ./ [ξ].
Proof. move=> ?? Eqv. apply Eqv. constructor. Qed.

Lemma proph_dep_constr {A B} (f: A → B) vπ ξl : vπ ./ ξl → f ∘ vπ ./ ξl.
Proof. move=> Dep ?? /Dep ?. by apply (f_equal f). Qed.

Local Lemma proph_dep_mono {A} ξl ζl (vπ: proph A) :
  ξl ⊆ ζl → vπ ./ ξl → vπ ./ ζl.
Proof. move=> In Dep ?? Eqv. apply Dep => ??. by apply Eqv, In. Qed.

Lemma proph_dep_constr2 {A B C} (f: A → B → C) vπ wπ ξl ζl :
  vπ ./ ξl → wπ ./ ζl → f ∘ vπ ⊛ wπ ./ ξl ++ ζl.
Proof.
  move=> Dep Dep' ?? Eqv.
  eapply proph_dep_mono, (.$ Eqv) in Dep, Dep'; [|set_solver..]=>/=. by f_equal.
Qed.

Lemma proph_dep_constr3 {A B C D} (f: A → B → C → D) uπ vπ wπ ξl₀ ξl₁ ξl₂ :
  uπ ./ ξl₀ → vπ ./ ξl₁ → wπ ./ ξl₂ → f ∘ uπ ⊛ vπ ⊛ wπ ./ ξl₀ ++ ξl₁ ++ ξl₂.
Proof.
  move=> Dep₀ Dep₁ Dep₂ ?? Eqv.
  eapply proph_dep_mono, (.$ Eqv) in Dep₀, Dep₁, Dep₂; [|set_solver..]=>/=. by f_equal.
Qed.

Lemma proph_dep_destr {A B} f `{!@Inj A B (=) (=) f} vπ ξl :
  f ∘ vπ ./ ξl → vπ ./ ξl.
Proof. by move=> Dep ?? /Dep/(inj f) ?. Qed.

Lemma proph_dep_destr2 {A B C} f `{!@Inj2 A B C (=) (=) (=) f} vπ wπ ξl :
  f ∘ vπ ⊛ wπ ./ ξl → vπ ./ ξl ∧ wπ ./ ξl.
Proof.
  move=> Dep. split; move=> ?? /Dep Eq; apply (inj2 f) in Eq; tauto.
Qed.

Lemma proph_dep_destr3 {A B C D} f `{!@Inj3 A B C D (=) (=) (=) (=) f} uπ vπ wπ ξl :
  f ∘ uπ ⊛ vπ ⊛ wπ ./ ξl → uπ ./ ξl ∧ vπ ./ ξl ∧ wπ ./ ξl.
Proof.
  move=> Dep. split; [|split]; move=> ?? /Dep/= Eq; apply (inj3 f) in Eq; tauto.
Qed.

Lemma proph_dep_singleton {A} (vπ: proph A) :
  (∀ u v : A, u = v) → vπ ./ [].
Proof. by intros ????. Qed.

Lemma proph_dep_eq {A} (vπ wπ: proph A) ξl :
  vπ ./ ξl → vπ = wπ → wπ ./ ξl.
Proof. by move=> ?<-. Qed.

Lemma proph_dep_eq_ext {A} (vπ wπ: proph A) ξl :
  vπ ./ ξl → (∀ π, vπ π = wπ π) → wπ ./ ξl.
Proof. unfold "./". intros Ha Hb π π' t. rewrite <- Hb. rewrite <- Hb. exact (Ha π π' t). Qed.

Lemma proph_dep_prod {A B} ξl ζl (vπ: proph (A * B)) :
  fst ∘ vπ ./ ξl → snd ∘ vπ ./ ζl → vπ ./ ξl ++ ζl.
Proof.
  move=> ??. rewrite (surjective_pairing_fun vπ). by apply proph_dep_constr2.
Qed.

Lemma proph_dep_list_prod {A B} ξl ζl (f: proph (list (A * B))) :
  map fst ∘ f ./ ξl → map snd ∘ f ./ ζl → f ./ ξl ++ ζl.
Proof. move=> ??. rewrite -(zip_fst_snd_fun f). by apply proph_dep_constr2. Qed.

Lemma proph_dep_vec_S {A n} ξl ζl (vπ: proph (vec A (S n))) :
  vhd ∘ vπ ./ ξl → vtl ∘ vπ ./ ζl → vπ ./ ξl ++ ζl.
Proof.
  move=> ??. rewrite (surjective_vcons_fun vπ). by apply proph_dep_constr2.
Qed.

Lemma proph_dep_vinsert {A n} (vπl: vec (proph A) n) i wπ ξ ζl ζl' :
  vapply (vtake i vπl) ./ ζl → wπ ./ [ξ] → vapply (vdrop' i vπl) ./ ζl' →
  vapply (vinsert i wπ vπl) ./ ζl ++ ξ :: ζl'.
Proof.
  move=> ???. rewrite vapply_insert_backmid.
  have ->: ξ :: ζl' = [ξ] ++ ζl' by done. by apply proph_dep_constr3.
Qed.

Lemma syn_indep {𝔄} (x: ~~𝔄) : vπ x ./ ξl x.
Proof.
  move: 𝔄 x. fix FIX 1. move=> 𝔄 x. destruct 𝔄; try (clear FIX; done).
   - destruct x; last by (clear FIX; done).
     simpl. apply proph_dep_constr. apply FIX.
   - induction x; first by (clear FIX; done). simpl. apply proph_dep_constr2.
      + apply FIX. + apply IHx.
   - induction x; first by (clear FIX; done). simpl.
     apply (proph_dep_constr2 (λ a b, @Vector.cons _ a _ b)).
      + apply FIX. + apply IHx.
   - destruct x. apply proph_dep_constr2; apply FIX.
   - destruct x.
      + apply proph_dep_constr. apply (FIX 𝔄1 i).
      + apply proph_dep_constr. apply (FIX 𝔄2 i).
   - induction l; first by (clear FIX; done). destruct x. apply proph_dep_constr2.
      + apply FIX. + apply IHl.
   - induction l as [|𝔄₀ 𝔄l]; first by (clear FIX; done).
     destruct x as [x|x].
     + apply (proph_dep_constr inl _ _ (FIX 𝔄₀ x)).
     + clear FIX. have h1 := IH𝔄l x.
       replace (@ξl (xsumₛ (@cons syn_type 𝔄₀ 𝔄l))
          (@inr (indep_interp_of_syn_type 𝔄₀) (@psum syn_type indep_interp_of_syn_type 𝔄l) x))
         with (@ξl (xsumₛ 𝔄l) x).
       * apply (proph_dep_constr inr _ _ h1).
       * simpl. destruct (to_xsum (psum_map1 (λ (A : syn_type) (x0 : ~~ A), ξl x0) x)). trivial.
   - destruct x. apply (proph_dep_constr (λ i, (_,i))). apply (FIX 𝔄).
   - destruct x as [[[[[l x0] ξi] d'] g'] idx]. simpl.
     set ξ := PrVar (uniq_cellₛ 𝔄 ↾ to_inh_syn_type (uniq_cell_dflt (vπ x0 inhabitant))) ξi.
     apply (proph_dep_constr2 (λ a b, (b, a)) (λ π, (π ξ).1) _ [ξ]).
     + apply (proph_dep_constr fst (λ π, π ξ)). apply proph_dep_one.
     + apply (FIX 𝔄).
   - destruct x as [[??]?]. clear FIX; done.
   - apply (FIX 𝔄).
   - induction l; first by (clear FIX; done). destruct x. apply proph_dep_constr2.
      + apply FIX. + apply IHl.
   - induction l as [|𝔄₀ 𝔄l]; first by (clear FIX; done).
     destruct x as [x|x].
     + apply (proph_dep_constr inl _ _ (FIX 𝔄₀ x)).
     + clear FIX. have h1 := IH𝔄l x.
       replace (@ξl (enumₛ e (@cons syn_type 𝔄₀ 𝔄l))
          (@inr (indep_interp_of_syn_type 𝔄₀) (@psum syn_type indep_interp_of_syn_type 𝔄l) x))
         with (@ξl (enumₛ e 𝔄l) x).
       * apply (proph_dep_constr inr _ _ h1).
       * simpl. destruct (to_xsum (psum_map1 (λ (A : syn_type) (x0 : ~~ A), ξl x0) x)). trivial.
   - induction x; first by (clear FIX; done). simpl. apply proph_dep_constr2.
      + apply FIX. + apply IHx.
   - destruct x as [cs os]. simpl. apply (proph_dep_constr (λ p, (cs, p))). revert os.
     induction l as [|𝔄₀ l IH]; intros os; first by (clear FIX; done).
     destruct os as [o os]. simpl. apply proph_dep_constr2.
      + destruct o as [y|]; [apply proph_dep_constr, FIX|clear FIX; done].
      + apply IH.
   - destruct x. apply (proph_dep_constr (λ i, (_,i))). apply (FIX 𝔄).
   - destruct x as [[[dm fv] dg] x]. apply (proph_dep_constr (λ i, (dm,i))). apply (FIX 𝔄).
   - destruct x. apply (proph_dep_constr (λ i, (_,i))). apply (FIX 𝔄).
   - clear FIX. apply proph_dep_one.
Qed.

(** * Prophecy Log *)

Record proph_log_item :=
  ProphLogItem { pli_pv: proph_var; pli_val: proph pli_pv.(pv_ty) }.
Local Notation ".{ ξ := vπ }" := (ProphLogItem ξ vπ)
  (at level 1, format ".{ ξ  :=  vπ }").

(** An entry of the log is an item together with a reservation flag:
  [None] means that the item is resolved, and [Some ζl] means that the
  variable is merely reserved (its value in the log being a placeholder),
  and that it will be resolved to a value depending on [ζl] and on variables
  that are unresolved at resolution time. *)
Local Definition proph_log_ent : Type := proph_log_item * option (list proph_var).
Local Definition proph_log := list proph_log_ent.

Local Definition res (L: proph_log) := (λ e, e.1.(pli_pv)) <$> L.
Local Arguments res : simpl never.

Local Definition proph_asn_eqv_out ξl π π' := ∀ξ, ξ ∉ ξl → π ξ = π' ξ.
Local Notation "π .≡~{ ξl }≡ π'" := (proph_asn_eqv_out ξl π π')
  (at level 70, format "π  .≡~{ ξl }≡  π'").
Local Definition proph_dep_out {A} (vπ: proph A) ξl :=
  ∀ π π', π .≡~{ ξl }≡ π' → vπ π = vπ π'.
Local Notation "vπ ./~ ξl" := (proph_dep_out vπ ξl)
  (at level 70, format "vπ  ./~  ξl").

(** A reserved entry records that its dependencies [ζl] were unresolved
  at (and before) its position in the log. *)
Local Definition rsv_ok (r: option (list proph_var)) ξl :=
  match r with None => True | Some ζl => ∀ζ, ζ ∈ ζl → ζ ∉ ξl end.

Local Fixpoint proph_log_ok (L: proph_log) :=
  match L with
  | [] => True
  | (.{ξ := vπ}, r) :: L' =>
      ξ ∉ res L' ∧ vπ ./~ ξ :: res L' ∧ rsv_ok r (ξ :: res L') ∧ proph_log_ok L'
  end.
Local Notation ".✓ L" := (proph_log_ok L) (at level 20, format ".✓  L").

Local Definition proph_sat π (L: list proph_log_item) :=
  Forall (λ pli, π pli.(pli_pv) = pli.(pli_val) π) L.
Local Notation "π ◁ L" := (proph_sat π L) (at level 70, format "π  ◁  L").

(** ** Basic Facts on the Log *)

Local Lemma res_cons e L : res (e :: L) = e.1.(pli_pv) :: res L.
Proof. done. Qed.
Local Lemma res_app_cons L1 e L2 :
  res (L1 ++ e :: L2) = res L1 ++ e.1.(pli_pv) :: res L2.
Proof. by rewrite /res fmap_app. Qed.
Local Lemma res_elem e L : e ∈ L → e.1.(pli_pv) ∈ res L.
Proof. apply (elem_of_list_fmap_1 (λ e, e.1.(pli_pv))). Qed.

Local Lemma pli_inj ξ vπ wπ : .{ξ := vπ} = .{ξ := wπ} → vπ = wπ.
Proof.
  move=> Eq.
  have := f_equal (λ pli, existT (P:=λ ζ, proph ζ.(pv_ty)) pli.(pli_pv) pli.(pli_val)) Eq.
  by move=> /= /(Eqdep_dec.inj_pair2_eq_dec _ proph_var_eq_dec _ _ _ _).
Qed.
Local Lemma pli_ent_eq ξ vπ wπ (r r': option (list proph_var)) :
  (.{ξ := wπ}, r') = (.{ξ := vπ}, r) ↔ (wπ, r') = (vπ, r).
Proof.
  split=> Eq; [|by case: Eq=> -> ->].
  have /pli_inj -> := f_equal fst Eq. by have /= -> := f_equal snd Eq.
Qed.

Local Lemma proph_dep_out_anti {A} (vπ: proph A) ξl ζl :
  ξl ⊆ ζl → vπ ./~ ζl → vπ ./~ ξl.
Proof.
  move=> Sub Dep ?? Eqv. apply Dep=> ? Nin. apply Eqv=> In. by apply Nin, Sub.
Qed.
Local Lemma rsv_ok_anti r ξl ζl : ξl ⊆ ζl → rsv_ok r ζl → rsv_ok r ξl.
Proof. case: r=> [?|] //= Sub Ok ζ /Ok Nin In. by apply Nin, Sub. Qed.

Local Lemma proph_log_ok_suffix L1 L2 : .✓ (L1 ++ L2) → .✓ L2.
Proof. elim: L1=> [|[[??]?] L1 IH] //= [_[_[_ /IH ?]]]. done. Qed.

Local Lemma proph_log_ok_prefix L1 L2 : .✓ (L1 ++ L2) → .✓ L1.
Proof.
  elim: L1=> [|[[ζ wπ] r] L1 IH] //= [Nin [Dep [Rsv /IH ?]]].
  have Sub: res L1 ⊆ res (L1 ++ L2) by rewrite /res fmap_app; set_solver.
  split; [set_solver|]. split; [|split; [|done]].
  - apply: proph_dep_out_anti Dep. set_solver.
  - apply: rsv_ok_anti Rsv. set_solver.
Qed.

Local Lemma proph_log_ok_unique L1 e L2 :
  .✓ (L1 ++ e :: L2) → e.1.(pli_pv) ∉ res (L1 ++ L2).
Proof.
  elim: L1=> [|[[ζ wπ] r] L1 IH].
  - by case: e=> [[??]?] /= [].
  - move=> /= [Nin [_ [_ /IH ?]]]. rewrite res_cons not_elem_of_cons.
    split; [|done]. move=> /= Eq. apply Nin. rewrite res_app_cons Eq. set_solver.
Qed.

(** Replacing an entry in place by one with the same variable *)
Local Lemma proph_log_ok_replace L1 e e' L2 :
  e.1.(pli_pv) = e'.1.(pli_pv) → .✓ (e' :: L2) →
  .✓ (L1 ++ e :: L2) → .✓ (L1 ++ e' :: L2).
Proof.
  move=> Eq ?. elim: L1=> [|[[ζ wπ] r] L1 IH]; [done|].
  have Eqr: res (L1 ++ e :: L2) = res (L1 ++ e' :: L2) by rewrite !res_app_cons Eq.
  rewrite /= Eqr. move=> [?[?[? /IH ?]]]. done.
Qed.

(** Deleting an entry: this only weakens the conditions of newer entries *)
Local Lemma proph_log_ok_delete L1 e L2 : .✓ (L1 ++ e :: L2) → .✓ (L1 ++ L2).
Proof.
  elim: L1=> [|[[ζ wπ] r] L1 IH]; [by case: e=> [[??]?] /= [?[?[??]]]|].
  have Sub: res (L1 ++ L2) ⊆ res (L1 ++ e :: L2).
  { rewrite res_app_cons /res fmap_app. set_solver. }
  move=> /= [Nin [Dep [Rsv /IH ?]]]. split; [set_solver|].
  split; [|split; [|done]].
  - apply: proph_dep_out_anti Dep. set_solver.
  - apply: rsv_ok_anti Rsv. set_solver.
Qed.

(** ** Satisfiability *)

Local Definition proph_upd ξ vπ π : proph_asn := λ ζ,
  match decide (ξ = ζ) with left eq => rew eq in vπ π | right _ => π ζ end.
Local Notation ":<[ ξ := vπ ]>" := (proph_upd ξ vπ)
  (at level 5, format ":<[ ξ  :=  vπ ]>").

Local Lemma proph_upd_lookup π ξ vπ : :<[ξ := vπ]> π ξ = vπ π.
Proof. rewrite /proph_upd. case (decide (ξ = ξ))=> [?|?]; by [simpl_eq|]. Qed.
Local Lemma proph_upd_lookup_ne π ξ vπ ζ : ξ ≠ ζ → :<[ξ := vπ]> π ζ = π ζ.
Proof. rewrite /proph_upd. by case (decide (ξ = ζ))=> [?|?]. Qed.

(** The assignment [π ! L] applies the resolved entries of [L] (from the oldest
  dependency, at the head, to the newest); a reserved entry is skipped, so that the
  variable keeps its value in [π] (as an unresolved one does). *)
Local Fixpoint proph_modify π (L: proph_log) :=
  match L with
  | [] => π
  | (.{ξ := vπ}, None) :: L' => proph_modify (:<[ξ := vπ]> π) L'
  | (_, Some _) :: L' => proph_modify π L'
  end.
Local Notation "π ! L" := (proph_modify π L) (at level 30, format "π  !  L").

(** The resolved items of a log *)
Local Fixpoint resd (L: proph_log) : list proph_log_item :=
  match L with
  | [] => []
  | (it, None) :: L' => it :: resd L'
  | (_, Some _) :: L' => resd L'
  end.

Local Lemma elem_of_resd it L : (it, None) ∈ L → it ∈ resd L.
Proof.
  elim: L=> [|[it' r] L IH]; [by rewrite elem_of_nil|].
  move=> /elem_of_cons [[= -> <-]|/IH ?] /=; [set_solver|]. destruct r; set_solver.
Qed.

Local Lemma proph_modify_eqv L : ∀π, π ! L .≡~{res L}≡ π.
Proof.
  elim L=>/= [|[[??][?|]]? IH]; [done|..]; rewrite res_cons /=;
    move=> > /not_elem_of_cons [??]; rewrite IH //. by apply proph_upd_lookup_ne.
Qed.

Local Lemma proph_modify_app π L1 L2 : π ! (L1 ++ L2) = (π ! L1) ! L2.
Proof. elim: L1 π=> [|[[??][?|]] L1 IH] π //=. Qed.

(** Pointwise equal assignments *)
Local Definition proph_asn_peq π π' := ∀ ξ, π ξ = π' ξ.
Local Notation "π =ₐ π'" := (proph_asn_peq π π') (at level 70).

Local Lemma proph_dep_out_peq {A} (vπ: proph A) ξl π π' : vπ ./~ ξl → π =ₐ π' → vπ π = vπ π'.
Proof. move=> Dep Eq. apply Dep=> ??. apply Eq. Qed.

Local Lemma proph_upd_peq ξ vπ π π' : vπ π = vπ π' → π =ₐ π' → :<[ξ := vπ]> π =ₐ :<[ξ := vπ]> π'.
Proof.
  move=> Eqv Eq ζ. case (decide (ξ = ζ))=> [<-|?].
  - by rewrite !proph_upd_lookup.
  - by rewrite !proph_upd_lookup_ne.
Qed.

Local Lemma proph_modify_peq L π π' : .✓ L → π =ₐ π' → π ! L =ₐ π' ! L.
Proof.
  elim: L π π'=> [|[[ξ vπ][?|]] L IH] π π' /=; [done|..]; move=> [_[Dep[_ Ok]]] Eq.
  - by apply IH.
  - apply IH; [done|]. apply proph_upd_peq; [|done]. by apply (proph_dep_out_peq _ _ _ _ Dep).
Qed.

Local Lemma proph_ok_modify_sat L : .✓ L → ∀π, π ! L ◁ resd L.
Proof.
  rewrite /proph_sat. elim: L=>/= [|[[ξ vπ] [ζl|]] L' IH]; [done|..].
  { move=> [_[_[_ /IH ?]]] π. done. }
  move=> [?[?[_ /IH ?]]]?. apply Forall_cons=>/=. split; [|done].
  rewrite proph_modify_eqv; [|done]. rewrite proph_upd_lookup.
  set L := (.{ξ := vπ}, @None (list proph_var)) :: L'.
  have Dep': vπ ./~ res L by done. symmetry. apply Dep', (proph_modify_eqv L).
Qed.

(** Updating, before [L1], the value of a variable whose entry is after [L1] (older) commutes with
  [L1]: the entries of [L1] neither resolve it nor depend on it. *)
Local Lemma proph_modify_upd_comm L1 e L2 (v: proph e.1.(pli_pv).(pv_ty)) π :
  .✓ (L1 ++ e :: L2) → (∀ π π', v π = v π') →
  :<[e.1.(pli_pv) := v]> π ! L1 =ₐ :<[e.1.(pli_pv) := v]> (π ! L1).
Proof.
  move=> + Hv. elim: L1 π=> [|[[ζ uπ] r] L1 IH] π /=; [by move=> _ ?|].
  move=> [Nin [Dep [_ Ok]]]. destruct r as [ζl|]; [by apply IH|].
  set ξ := e.1.(pli_pv).
  have Ne: ζ ≠ ξ. { move=> Eq. apply Nin. rewrite res_app_cons Eq. set_solver. }
  have Dξ: uπ (:<[ξ := v]> π) = uπ π.
  { apply Dep=> η /not_elem_of_cons [_ Nη]. rewrite proph_upd_lookup_ne //.
    move=> Eq. apply Nη. rewrite -Eq res_app_cons. set_solver. }
  move=> η. rewrite (proph_modify_peq L1 _ (:<[ξ := v]> (:<[ζ := uπ]> π))).
  - by apply IH.
  - by eapply proph_log_ok_prefix.
  - move=> η'. case (decide (ξ = η'))=> [Eξ|Nξ]; case (decide (ζ = η'))=> [Eζ|Nζ].
    + exfalso. apply Ne. congruence.
    + subst η'. rewrite proph_upd_lookup proph_upd_lookup_ne // proph_upd_lookup. apply Hv.
    + subst η'. rewrite proph_upd_lookup proph_upd_lookup_ne // proph_upd_lookup //.
    + by rewrite !proph_upd_lookup_ne.
Qed.



(** ** Constraints

  A variable can be introduced with a constraint [pc_P] on its value
  ([proph_intro_constr]); every resolution of the variable must then satisfy it (as an
  observation), and the constraint holds as an observation at once
  ([proph_constr_obs]). In the model, the constraints are a list [Cl] with distinct
  variables and inhabited constraints; [π ⊨ Cl] is their satisfaction. The invariant
  [proph_cinv L Cl] says that [π ! L] satisfies the constraints whenever the base
  assignment [π] does; since a base assignment satisfying the (inhabited) constraints
  exists, so does an assignment satisfying both the log and the constraints
  ([proph_obs_sat]). *)
Record proph_cst := ProphCst { pc_pv: proph_var; pc_P: pc_pv.(pv_ty) → Prop }.

Local Definition proph_cst_sat π (Cl: list proph_cst) :=
  Forall (λ c, c.(pc_P) (π c.(pc_pv))) Cl.
Local Notation "π ⊨ Cl" := (proph_cst_sat π Cl) (at level 70, format "π  ⊨  Cl").

Local Lemma pc_inj ξ P Q : ProphCst ξ P = ProphCst ξ Q → P = Q.
Proof.
  move=> Eq.
  have := f_equal (λ c, existT (P:=λ ζ, ζ.(pv_ty) → Prop) c.(pc_pv) c.(pc_P)) Eq.
  by move=> /= /(Eqdep_dec.inj_pair2_eq_dec _ proph_var_eq_dec _ _ _ _).
Qed.

Local Lemma proph_cst_sat_peq π π' Cl : π =ₐ π' → π ⊨ Cl → π' ⊨ Cl.
Proof. move=> Eq H. apply (Forall_impl _ _ _ H)=> c. by rewrite Eq. Qed.

Local Lemma NoDup_fmap_inj_on {A B} (f: A → B) (l: list A) a b :
  NoDup (f <$> l) → a ∈ l → b ∈ l → f a = f b → a = b.
Proof.
  move=> ND /elem_of_list_lookup [i Hi] /elem_of_list_lookup [j Hj] Eq.
  have Eij: i = j; [|by subst; congruence].
  eapply NoDup_lookup; [done|by rewrite list_lookup_fmap Hi|by rewrite list_lookup_fmap Hj Eq].
Qed.

Local Lemma proph_cst_base Cl :
  NoDup (pc_pv <$> Cl) → Forall (λ c, ∃ w, c.(pc_P) w) Cl → ∃ π, π ⊨ Cl.
Proof.
  elim: Cl=> [|[ξ P] Cl IH] /=; [move=> _ _; exists (λ _, inhabitant); constructor|].
  move=> /NoDup_cons [Nin ND] /Forall_cons [[w Hw] /(IH ND) [π Sat]].
  exists (:<[ξ := λ _, w]> π). apply Forall_cons. split=>/=.
  - by rewrite proph_upd_lookup.
  - apply Forall_forall=> c In. move: Sat=> /Forall_forall /(_ _ In).
    rewrite proph_upd_lookup_ne //. move=> Eq. apply Nin. rewrite Eq.
    by apply elem_of_list_fmap_1.
Qed.

Local Definition proph_cinv (L: proph_log) (Cl: list proph_cst) :=
  NoDup (pc_pv <$> Cl) ∧ Forall (λ c, ∃ w, c.(pc_P) w) Cl ∧ ∀ π, π ⊨ Cl → π ! L ⊨ Cl.

(** An observation, justified by resolved items [L'] and constraints [Cl'] of the state,
  holds at [π ! L] for every base [π] that satisfies the constraints. *)
Local Lemma proph_obs_at L Cl L' Cl' (φπ: proph Prop) π :
  .✓ L → proph_cinv L Cl → π ⊨ Cl → (∀ ρ, ρ ◁ L' → ρ ⊨ Cl' → φπ ρ) →
  (∀ it, it ∈ L' → it ∈ resd L) → (∀ c, c ∈ Cl' → c ∈ Cl) → φπ (π ! L).
Proof.
  move=> Ok [_[_ Inv]] Sat J InL InC. apply J.
  - move: (proph_ok_modify_sat L Ok π)=> /Forall_forall ?. apply Forall_forall=> ??. auto.
  - move: (Inv π Sat)=> /Forall_forall ?. apply Forall_forall=> ??. auto.
Qed.

Local Lemma proph_cinv_skip L L' Cl :
  (∀ π, π ! L' =ₐ π ! L) → proph_cinv L Cl → proph_cinv L' Cl.
Proof.
  move=> Eq [?[? Inv]]. split; [done|]. split; [done|]=> π /Inv.
  apply proph_cst_sat_peq=> ?. by rewrite Eq.
Qed.

Local Lemma proph_cinv_add L Cl ξ P w :
  ξ ∉ res L → ξ ∉ pc_pv <$> Cl → P w → proph_cinv L Cl → proph_cinv L (ProphCst ξ P :: Cl).
Proof.
  move=> NinL NinC Hw [ND [Inh Inv]]. split; [by apply NoDup_cons|].
  split; [apply Forall_cons; split; [by exists w|done]|].
  move=> π /Forall_cons [/= HP /Inv Sat]. apply Forall_cons. split; [|done]=>/=.
  by rewrite proph_modify_eqv.
Qed.

(** Resolving [ξ] (with the constraint [C]) at the head of the log, with a justification
  of [C] at the value. *)
Local Lemma proph_cinv_resolve L Cl L' Cl' ξ (C: ξ.(pv_ty) → Prop) vπ :
  .✓ L → proph_cinv L Cl → ProphCst ξ C ∈ Cl → ξ ∉ res L → vπ ./~ ξ :: res L →
  (∀ ρ, ρ ◁ L' → ρ ⊨ Cl' → C (vπ ρ)) →
  (∀ it, it ∈ L' → it ∈ resd L) → (∀ c, c ∈ Cl' → c ∈ Cl) →
  proph_cinv ((.{ξ := vπ}, None) :: L) Cl.
Proof.
  move=> Ok CI InC Out Dep J InL' InC'. have CI' := CI. destruct CI as [ND [Inh Inv]].
  split; [done|]. split; [done|]=> π Sat /=. apply Inv.
  apply Forall_forall=> c In. case (decide (ξ = c.(pc_pv)))=> [Eq|?].
  - have ->: c = ProphCst ξ C by apply (NoDup_fmap_inj_on pc_pv Cl).
    rewrite /= proph_upd_lookup.
    have ->: vπ π = vπ (π ! L).
    { apply Dep=> ζ /not_elem_of_cons [_ ?]. by rewrite proph_modify_eqv. }
    by apply (proph_obs_at L Cl L' Cl').
  - rewrite proph_upd_lookup_ne //. by move: Sat=> /Forall_forall /(_ _ In).
Qed.

(** Resolving a reserved entry of [ξ] in place. *)
Local Lemma proph_cinv_resolve_rsv L1 L2 Cl L' Cl' ξ (C: ξ.(pv_ty) → Prop) wπ ζl vπ :
  .✓ (L1 ++ (.{ξ := wπ}, Some ζl) :: L2) → proph_cinv (L1 ++ (.{ξ := wπ}, Some ζl) :: L2) Cl →
  ProphCst ξ C ∈ Cl → vπ ./~ ξ :: res L2 →
  (∀ ρ, ρ ◁ L' → ρ ⊨ Cl' → C (vπ ρ)) →
  (∀ it, it ∈ L' → it ∈ resd (L1 ++ (.{ξ := wπ}, Some ζl) :: L2)) → (∀ c, c ∈ Cl' → c ∈ Cl) →
  proph_cinv (L1 ++ (.{ξ := vπ}, None) :: L2) Cl.
Proof.
  set L := L1 ++ (.{ξ := wπ}, Some ζl) :: L2.
  move=> Ok CI InC Dep J InL' InC'. have CI' := CI. destruct CI as [ND [Inh Inv]].
  have Ok2: .✓ L2. { by move: (proph_log_ok_suffix L1 _ Ok)=> /= [_[_[_ ?]]]. }
  split; [done|]. split; [done|]=> π Sat.
  set σ := π ! L1. set π' := :<[ξ := λ _, vπ σ]> π.
  have Eσ: π ! L = σ ! L2 by rewrite /L proph_modify_app.
  have HC: C (vπ σ).
  { have ->: vπ σ = vπ (σ ! L2).
    { apply Dep=> ζ /not_elem_of_cons [_ ?]. by rewrite proph_modify_eqv. }
    rewrite -Eσ. by apply (proph_obs_at L Cl L' Cl'). }
  have Sat': π' ⊨ Cl.
  { apply Forall_forall=> c In. case (decide (ξ = c.(pc_pv)))=> [Eq|?].
    - have ->: c = ProphCst ξ C by apply (NoDup_fmap_inj_on pc_pv Cl).
      by rewrite /= /π' proph_upd_lookup.
    - rewrite /π' proph_upd_lookup_ne //. by move: Sat=> /Forall_forall /(_ _ In). }
  move: (Inv π' Sat'). apply proph_cst_sat_peq=> η.
  rewrite /L !proph_modify_app /=.
  rewrite (proph_modify_peq L2 _ (:<[ξ := λ _, vπ σ]> σ)) //.
  apply (proph_modify_upd_comm L1 (.{ξ := wπ}, Some ζl) L2); [done|by move=> ??].
Qed.

(** * Prophecy Camera *)

(** An item is either a fractional token, an (exclusive) reservation recording
  its dependencies, or an (agreeing) resolved value. *)
Local Definition proph_itemR (𝔄i: syn_typei) :=
  csumR fracR (csumR (exclR (leibnizO (list proph_var))) (agreeR (leibnizO (proph 𝔄i)))).
Local Definition proph_gmapUR 𝔄i := gmapUR positive (proph_itemR 𝔄i).
Local Definition proph_smryUR := discrete_funUR proph_gmapUR.
Definition prophUR: ucmra := authUR proph_smryUR.

Local Definition aitem {𝔄i} vπ : proph_itemR 𝔄i := Cinr (Cinr (to_agree vπ)).
Local Definition fitem {𝔄i} (q: Qp) : proph_itemR 𝔄i := Cinl q.
Local Definition ritem {𝔄i} (ζl: list proph_var) : proph_itemR 𝔄i := Cinr (Cinl (Excl ζl)).
Local Definition ent_item {𝔄i} vπ (r: option (list proph_var)) : proph_itemR 𝔄i :=
  match r with None => aitem vπ | Some ζl => ritem ζl end.
Local Definition line ξ it : proph_smryUR := .{[ξ.(pv_ty) := {[ξ.(pv_id) := it]}]}.
Local Definition add_line ξ it (S: proph_smryUR) : proph_smryUR :=
  .<[ξ.(pv_ty) := <[ξ.(pv_id) := it]> (S ξ.(pv_ty))]> S.

(** The constraint camera: the agreed constraint of each constrained variable. *)
Local Definition proph_cst_gmapUR (𝔄i: syn_typei) :=
  gmapUR positive (agreeR (leibnizO (𝔄i → Prop))).
Local Definition proph_cst_smryUR := discrete_funUR proph_cst_gmapUR.
Definition prophCUR: ucmra := authUR proph_cst_smryUR.

Local Definition cline ξ (P: ξ.(pv_ty) → Prop) : proph_cst_smryUR :=
  .{[ξ.(pv_ty) := {[ξ.(pv_id) := to_agree P]}]}.
Local Definition add_cline ξ (P: ξ.(pv_ty) → Prop) (M: proph_cst_smryUR) : proph_cst_smryUR :=
  .<[ξ.(pv_ty) := <[ξ.(pv_id) := to_agree P]> (M ξ.(pv_ty))]> M.

Definition prophΣ: gFunctors := #[GFunctor prophUR; GFunctor prophCUR].
Class prophPreG Σ := ProphPreG {
  #[global] proph_preG_inG :: inG Σ prophUR;
  #[global] proph_preG_cinG :: inG Σ prophCUR
}.
Class prophG Σ := ProphG { #[global] proph_inG :: prophPreG Σ; proph_name: gname;
  proph_cname: gname }.
Global Instance subG_prophPreG Σ : subG prophΣ Σ → prophPreG Σ.
Proof. solve_inG. Qed.

(** The prophecy invariant lives inside the lifetime logic's guarding namespace
    ([NllftG = nroot .@ "leaf_lifetime_logic" .@ "guarding"]), so that guards at mask
    [↑NllftG] (e.g., shared borrows) can consult it. *)
Definition prophN: namespace := nroot .@ "leaf_lifetime_logic" .@ "guarding" .@ "proph".

Lemma prophN_sub_llft : ↑prophN ⊆ (↑(nroot .@ "leaf_lifetime_logic") : coPset).
Proof. solve_ndisj. Qed.
Lemma prophN_sub_llftG :
  ↑prophN ⊆ (↑(nroot .@ "leaf_lifetime_logic" .@ "guarding") : coPset).
Proof. solve_ndisj. Qed.
(** Since [prophN] is nested three levels deep, the default search depth of
    [solve_ndisj] does not suffice for some goals. *)
Ltac solve_ndisj_deep :=
  repeat match goal with
  | H : _ ∪ _ ⊆ _ |- _ => apply union_subseteq in H as [??]
  end;
  solve [eauto 16 with ndisj].
(** A shortcut for [solve_ndisj]: [prophN] is disjoint from what the lifetime logic's
    namespace is disjoint from. *)
Lemma prophN_disj_llft (E: coPset) :
  ↑(nroot .@ "leaf_lifetime_logic") ## E → ↑prophN ## E.
Proof. intros. have ? := prophN_sub_llft. set_solver. Qed.
Global Hint Resolve prophN_disj_llft : ndisj.

(** ** Camera Facts *)

Local Lemma aitem_inj {𝔄i: syn_typei} (vπ wπ: proph 𝔄i) :
  Some (aitem vπ) ≡ Some (aitem wπ) → vπ = wπ.
Proof. by move=> /(inj (Some ∘ aitem)). Qed.
Local Lemma ritem_inj {𝔄i: syn_typei} ζl ζl' :
  Some (@ritem 𝔄i ζl) ≡ Some (ritem ζl') → ζl = ζl'.
Proof.
  move=> Eq. apply (inj Some) in Eq. apply (inj Cinr) in Eq.
  apply (inj Cinl) in Eq. by apply (inj Excl) in Eq.
Qed.
Local Lemma aitem_ritem_ne {𝔄i: syn_typei} (vπ: proph 𝔄i) ζl :
  ¬ Some (aitem vπ) ≡ Some (ritem ζl).
Proof. move=> Eq. apply (inj Some), (inj Cinr) in Eq. inversion Eq. Qed.
Local Lemma ritem_aitem_ne {𝔄i: syn_typei} (vπ: proph 𝔄i) ζl :
  ¬ Some (ritem ζl) ≡ Some (aitem vπ).
Proof. move=> Eq. apply (inj Some), (inj Cinr) in Eq. inversion Eq. Qed.

Local Lemma fitem_Cinr_included {𝔄i: syn_typei} q b : ¬ Some (@fitem 𝔄i q) ≼ Some (Cinr b).
Proof. by move=> /Some_csum_included [|[[?[?[_[?]]]]|[?[?[?]]]]]. Qed.

Local Lemma aitem_included {𝔄i: syn_typei} (vπ: proph 𝔄i) it :
  ✓ it → Some (aitem vπ) ≼ Some it → it ≡ aitem vπ.
Proof.
  rewrite /aitem.
  move=> Val /Some_included [?|Inc]; [done|].
  move: Inc Val=> /csum_included [->|[[?[?[??]]]|[b [b' [Eb [-> Inc]]]]]] //.
  move: Eb Inc=> [<-] Inc /Cinr_valid Val. f_equiv.
  move: Inc Val=> /csum_included [->|[[?[?[??]]]|[c [c' [Ec [-> Inc]]]]]] //.
  move: Ec Inc=> [<-] Inc /Cinr_valid /to_agree_uninj [w Ew]. f_equiv.
  rewrite -Ew in Inc *. by move: Inc=> /to_agree_included ->.
Qed.

Local Lemma add_line_lookup ξ it S : add_line ξ it S ξ.(pv_ty) !! ξ.(pv_id) = Some it.
Proof. by rewrite /add_line discrete_fun_lookup_insert lookup_insert. Qed.
Local Lemma add_line_lookup_ne ξ ζ it S : ξ ≠ ζ →
  add_line ξ it S ζ.(pv_ty) !! ζ.(pv_id) = S ζ.(pv_ty) !! ζ.(pv_id).
Proof.
  move: ξ it ζ=> [𝔄i i] it [𝔅i j] Ne. rewrite /add_line /discrete_fun_insert /=.
  case (decide (𝔄i = 𝔅i))=>// ?. subst=>/=.
  case (decide (i = j))=> [?|?]; [|by rewrite lookup_insert_ne]. by subst.
Qed.

(** * Iris Propositions *)

Local Definition proph_sim (S: proph_smryUR) (L: proph_log) :=
  (∀ξ vπ, S ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (aitem vπ) ↔ (.{ξ := vπ}, None) ∈ L) ∧
  (∀ξ ζl, S ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (ritem ζl) ↔
    ∃vπ, (.{ξ := vπ}, Some ζl) ∈ L).
Local Notation "S :~ L" := (proph_sim S L) (at level 70, format "S  :~  L").

(** ** Updating the Simulation *)

Local Lemma proph_sim_fitem S L L' ξ :
  S :~ L → (∀ e, ξ ≠ e.1.(pli_pv) → e ∈ L' ↔ e ∈ L) →
  (∀ wπ r, (.{ξ := wπ}, r) ∉ L') → add_line ξ (fitem 1) S :~ L'.
Proof.
  move=> [SimA SimR] Oth Here. split.
  - move=> ζ wπ. case (decide (ξ = ζ))=> [?|Ne].
    + subst ζ. rewrite add_line_lookup.
      split; [by move=> Eq; apply (inj Some) in Eq; inversion Eq|by move=> /Here].
    + rewrite add_line_lookup_ne; [|done]. by rewrite SimA Oth.
  - move=> ζ ζl. case (decide (ξ = ζ))=> [?|Ne].
    + subst ζ. rewrite add_line_lookup.
      split; [by move=> Eq; apply (inj Some) in Eq; inversion Eq|by move=> [? /Here]].
    + rewrite add_line_lookup_ne; [|done]. rewrite SimR.
      split=> [[w ?]|[w ?]]; exists w; by apply Oth.
Qed.

Local Lemma proph_sim_add S L L' ξ vπ r :
  S :~ L → (∀ e, ξ ≠ e.1.(pli_pv) → e ∈ L' ↔ e ∈ L) →
  (∀ wπ r', (.{ξ := wπ}, r') ∈ L' ↔ (wπ, r') = (vπ, r)) →
  add_line ξ (ent_item vπ r) S :~ L'.
Proof.
  move=> [SimA SimR] Oth Here. split.
  - move=> ζ wπ. case (decide (ξ = ζ))=> [?|Ne].
    + subst ζ. rewrite add_line_lookup Here. destruct r as [ζl|]=>/=; split.
      * by move=> /ritem_aitem_ne.
      * by move=> [=].
      * by move=> /aitem_inj ->.
      * by move=> [= ->].
    + rewrite add_line_lookup_ne; [|done]. by rewrite SimA Oth.
  - move=> ζ ζl. case (decide (ξ = ζ))=> [?|Ne].
    + subst ζ. rewrite add_line_lookup. setoid_rewrite Here.
      destruct r as [ζl'|]=>/=; split.
      * move=> /ritem_inj ->. by exists vπ.
      * by move=> [? [= _ ->]].
      * by move=> /aitem_ritem_ne.
      * by move=> [? [=]].
    + rewrite add_line_lookup_ne; [|done]. rewrite SimR.
      split=> [[w ?]|[w ?]]; exists w; by apply Oth.
Qed.

Local Lemma proph_sim_fresh S L ξ :
  S :~ L → S ξ.(pv_ty) !! ξ.(pv_id) = None → add_line ξ (fitem 1) S :~ L.
Proof.
  move=> Sim EqNone. apply (proph_sim_fitem _ _ _ _ Sim); [done|].
  move=> wπ [ζl|] In.
  - have: S ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (ritem ζl).
    { apply (proj2 Sim ξ ζl). by exists wπ. }
    rewrite EqNone. by inversion 1.
  - have: S ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (aitem wπ) by apply (proj1 Sim ξ wπ).
    rewrite EqNone. by inversion 1.
Qed.

Local Lemma proph_sim_cons S L ξ vπ r :
  S :~ L → ξ ∉ res L → add_line ξ (ent_item vπ r) S :~ (.{ξ := vπ}, r) :: L.
Proof.
  move=> Sim Out. apply (proph_sim_add _ _ _ _ _ _ Sim).
  - move=> e Ne. rewrite elem_of_cons.
    have ?: e ≠ (.{ξ := vπ}, r) by move=> ?; subst e; by apply Ne.
    tauto.
  - move=> wπ r'. rewrite elem_of_cons pli_ent_eq.
    have ?: (.{ξ := wπ}, r') ∉ L by move=> /res_elem /Out.
    tauto.
Qed.

Local Lemma proph_sim_replace S L1 L2 ξ vπ r vπ' r' :
  S :~ L1 ++ (.{ξ := vπ}, r) :: L2 → ξ ∉ res (L1 ++ L2) →
  add_line ξ (ent_item vπ' r') S :~ L1 ++ (.{ξ := vπ'}, r') :: L2.
Proof.
  move=> Sim Out. apply (proph_sim_add _ _ _ _ _ _ Sim).
  - move=> e Ne. rewrite !elem_of_app !elem_of_cons.
    have Ne': ∀ wπ r'', e ≠ (.{ξ := wπ}, r'') by move=> ?? ?; subst e; by apply Ne.
    move: (Ne' vπ r) (Ne' vπ' r'). tauto.
  - move=> wπ r''. rewrite !elem_of_app elem_of_cons pli_ent_eq.
    have: (.{ξ := wπ}, r'') ∉ L1 ++ L2 by move=> /res_elem /Out.
    rewrite elem_of_app. tauto.
Qed.

Local Lemma proph_sim_delete S L1 L2 ξ vπ r :
  S :~ L1 ++ (.{ξ := vπ}, r) :: L2 → ξ ∉ res (L1 ++ L2) →
  add_line ξ (fitem 1) S :~ L1 ++ L2.
Proof.
  move=> Sim Out. apply (proph_sim_fitem _ _ _ _ Sim).
  - move=> e Ne. rewrite !elem_of_app elem_of_cons.
    have ?: e ≠ (.{ξ := vπ}, r) by move=> ?; subst e; by apply Ne.
    tauto.
  - by move=> ?? /res_elem /Out.
Qed.

(** ** The Simulation of the Constraints *)

Local Definition proph_csim (M: proph_cst_smryUR) (Cl: list proph_cst) :=
  ∀ ξ P, M ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (to_agree (A:=leibnizO _) P) ↔ ProphCst ξ P ∈ Cl.

Local Lemma add_cline_lookup ξ P M :
  add_cline ξ P M ξ.(pv_ty) !! ξ.(pv_id) = Some (to_agree (A:=leibnizO _) P).
Proof. by rewrite /add_cline discrete_fun_lookup_insert lookup_insert. Qed.
Local Lemma add_cline_lookup_ne ξ ζ P M : ξ ≠ ζ →
  add_cline ξ P M ζ.(pv_ty) !! ζ.(pv_id) = M ζ.(pv_ty) !! ζ.(pv_id).
Proof.
  move: ξ P ζ=> [𝔄i i] P [𝔅i j] Ne. rewrite /add_cline /discrete_fun_insert /=.
  case (decide (𝔄i = 𝔅i))=>// ?. subst=>/=.
  case (decide (i = j))=> [?|?]; [|by rewrite lookup_insert_ne]. by subst.
Qed.

Local Lemma proph_csim_none M Cl ξ :
  proph_csim M Cl → M ξ.(pv_ty) !! ξ.(pv_id) = None → ξ ∉ pc_pv <$> Cl.
Proof.
  move=> Sim EqN /elem_of_list_fmap [[ζ P] [/= Eq In]]. subst ξ.
  move: In=> /(proj2 (Sim ζ P)). rewrite EqN. by inversion 1.
Qed.

Local Lemma proph_csim_add M Cl ξ P :
  proph_csim M Cl → M ξ.(pv_ty) !! ξ.(pv_id) = None →
  proph_csim (add_cline ξ P M) (ProphCst ξ P :: Cl).
Proof.
  move=> Sim EqN ζ Q. rewrite elem_of_cons. case (decide (ξ = ζ))=> [?|Ne].
  - subst ζ. rewrite add_cline_lookup. split.
    + move=> Eq. apply (inj Some), to_agree_inj in Eq. have EqPQ: P = Q := Eq. subst. by left.
    + move=> [/pc_inj ->//|In]. move: In=> /(proj2 (Sim ξ Q)). rewrite EqN. by inversion 1.
  - rewrite add_cline_lookup_ne // Sim. split; [by right|]. move=> [Eq|//].
    case Ne. by have := f_equal pc_pv Eq.
Qed.

Section defs.
Context `{!invGS Σ, !prophG Σ}.

(** Prophecy Context *)
Definition proph_inv: iProp Σ :=
  ∃ S M, ⌜∃ L Cl, .✓ L ∧ S :~ L ∧ proph_csim M Cl ∧ proph_cinv L Cl⌝ ∗
    own proph_name (● S) ∗ own proph_cname (● M).
(** The prophecy context is a Leaf guard, so that it can be combined with other guards. *)
Definition proph_ctx: iProp Σ := True &&{↑prophN}&&> ▷ proph_inv.

(** Prophecy Token *)
Definition proph_tok (ξ: proph_var) (q: Qp) : iProp Σ :=
  own proph_name (◯ line ξ (fitem q)).

(** Prophecy Constraint: [ξ] was introduced with the constraint [P]. *)
Definition proph_constr (ξ: proph_var) (P: ξ.(pv_ty) → Prop) : iProp Σ :=
  own proph_cname (◯ cline ξ P).

(** Prophecy Observation *)
Local Definition proph_atom pli : iProp Σ :=
  own proph_name (◯ line pli.(pli_pv) (aitem pli.(pli_val))).
Local Definition proph_catom (c: proph_cst) : iProp Σ := proph_constr c.(pc_pv) c.(pc_P).
Definition proph_obs (φπ: proph Prop) : iProp Σ :=
  ∃ L Cl, ⌜∀π, π ◁ L → π ⊨ Cl → φπ π⌝ ∗
    ([∗ list] pli ∈ L, proph_atom pli) ∗ [∗ list] c ∈ Cl, proph_catom c.

(** Resolution Reservation *)
(** [proph_reserved ξ ζl] is obtained by giving up [1:[ξ]]. It commits [ξ] to
  be (possibly) resolved later to a value depending on [ζl] (and on currently
  unresolved variables), without requiring tokens for [ζl] at that time. *)
Definition proph_reserved (ξ: proph_var) (ζl: list proph_var) : iProp Σ :=
  own proph_name (◯ line ξ (ritem ζl)).
End defs.

Notation "q :[ ξ ]" := (proph_tok ξ q)
  (at level 2, left associativity, format "q :[ ξ ]") : bi_scope.
Notation "q :+[ ξl ]" := ([∗ list] ξ ∈ ξl, q:[ξ])%I
  (at level 2, left associativity, format "q :+[ ξl ]") : bi_scope.
Notation ".⟨ φπ ⟩" := (proph_obs φπ%type%stdpp)
  (at level 1, format ".⟨ φπ ⟩") : bi_scope.
Notation "⟨ π , φ ⟩" := (proph_obs (λ π, φ%type%stdpp))
  (at level 1, format "⟨ π ,  φ ⟩") : bi_scope.

(** * Iris Lemmas *)

Section proph.
Context `{!invGS Σ, !prophG Σ}.

(** Instances *)

Global Instance proph_ctx_persistent: Persistent proph_ctx := _.

Global Instance proph_tok_timeless q ξ : Timeless q:[ξ] := _.
Global Instance proph_tok_fractional ξ : Fractional (λ q, q:[ξ]%I).
Proof.
  move=> ??. by rewrite -own_op -auth_frag_op discrete_fun_singleton_op
    singleton_op -Cinl_op.
Qed.
Global Instance proph_tok_as_fractional q ξ : AsFractional q:[ξ] (λ q, q:[ξ]%I) q.
Proof. split; by [|apply _]. Qed.
(*
Global Instance frame_proph_tok p ξ q1 q2 RES :
  FrameFractionalHyps p q1:[ξ] (λ q, q:[ξ])%I RES q1 q2 →
  Frame p q1:[ξ] q2:[ξ] RES | 5.
Proof. apply: frame_fractional. Qed.
*)

Global Instance proph_toks_as_fractional q ξl : AsFractional q:+[ξl] (λ q, q:+[ξl]%I) q.
Proof. split; by [|apply _]. Qed.
(*
Global Instance frame_proph_toks p ξl q1 q2 RES :
  FrameFractionalHyps p q1:+[ξl] (λ q, q:+[ξl])%I RES q1 q2 →
  Frame p q1:+[ξl] q2:+[ξl] RES | 5.
Proof. apply: frame_fractional. Qed.
*)

Global Instance proph_constr_persistent ξ P : Persistent (proph_constr ξ P) := _.
Global Instance proph_constr_timeless ξ P : Timeless (proph_constr ξ P) := _.
Global Instance proph_obs_persistent φπ : Persistent .⟨φπ⟩ := _.
Global Instance proph_obs_timeless φπ : Timeless .⟨φπ⟩ := _.
Global Instance proph_obs_mono :
  Proper (pointwise_relation _ impl ==> (⊢)) proph_obs.
Proof.
  move=> ?? Imp. rewrite /proph_obs. iIntros "(%L & %Cl & %H & ?)". iExists L, Cl. iFrame.
  iPureIntro=> ???. by apply Imp, H.
Qed.
Global Instance proph_obs_proper :
  Proper (pointwise_relation _ (↔) ==> (⊣⊢)) proph_obs.
Proof.
  move=> ?? Iff. apply bi.equiv_entails_2; apply proph_obs_mono=> ?; rewrite /impl; apply Iff.
Qed.

(** Manipulating Tokens *)

Lemma proph_tok_singleton ξ q : q:[ξ] ⊣⊢ q:+[[ξ]].
Proof. by rewrite/= right_id. Qed.

Lemma proph_tok_combine ξl ζl q q' :
  q:+[ξl] -∗ q':+[ζl] -∗
    ∃q'', q'':+[ξl ++ ζl] ∗ (q'':+[ξl ++ ζl] -∗ q:+[ξl] ∗ q':+[ζl]).
Proof. 
  case (Qp.lower_bound q q')=> [q''[?[?[->->]]]]. iIntros "[ξl ξl'][ζl ζl']".
  iExists q''. iFrame "ξl ζl". iIntros "[ξl ζl]".
  iSplitL "ξl ξl'"; iApply fractional_split; iFrame.
Qed. 

Local Lemma proph_ctx_inv : proph_ctx ⊢ inv prophN proph_inv.
Proof. apply inv_from_guards. Qed.

Global Instance proph_inv_timeless : Timeless proph_inv.
Proof. apply _. Qed.

(** Initialization *)

Lemma proph_init `{!prophPreG Σ} E :
  ↑prophN ⊆ E → ⊢ |={E}=> ∃_: prophG Σ, proph_ctx.
Proof.
  move=> ?. iMod (own_alloc (● (ε: proph_smryUR))) as (γ) "●ε"; [by apply auth_auth_valid|].
  iMod (own_alloc (● (ε: proph_cst_smryUR))) as (γc) "●εc"; [by apply auth_auth_valid|].
  set IProphG := ProphG Σ _ γ γc. iExists IProphG.
  iMod (guards_alloc _ prophN proph_inv with "[●ε ●εc]") as "?"; [|done]. iModIntro.
  iExists _, _. iFrame "●ε ●εc". iPureIntro. exists [], []. split; [done|].
  split; [split=> ??; rewrite lookup_empty; (split; [by inversion 1|])|].
  - by move=> /elem_of_nil.
  - by move=> [? /elem_of_nil].
  - split; [move=> ??; rewrite lookup_empty; split; [by inversion 1|by move=> /elem_of_nil]|].
    split; [constructor|]. split; [constructor|]. done.
Qed.

(** Taking 𝔄i Fresh Prophecy Variable *)

Local Lemma proph_sim_none_res S L ξ :
  S :~ L → S ξ.(pv_ty) !! ξ.(pv_id) = None → ξ ∉ res L.
Proof.
  move=> [SimA SimR] EqN /elem_of_list_fmap [[[ζ vπ] r] [/= Eq In]]. subst ξ.
  destruct r as [ζl|].
  - have: S ζ.(pv_ty) !! ζ.(pv_id) ≡ Some (ritem ζl) by apply SimR; exists vπ.
    rewrite EqN. by inversion 1.
  - have: S ζ.(pv_ty) !! ζ.(pv_id) ≡ Some (aitem vπ) by apply SimA.
    rewrite EqN. by inversion 1.
Qed.

(** A fresh variable with the constraint [P], inhabited by [w]. *)
Lemma proph_intro_constr (𝔄i: syn_typei) (I: gset positive) (P: 𝔄i → Prop) (w: 𝔄i) E :
  P w → ↑prophN ⊆ E →
  proph_ctx ={E}=∗ ∃i, ⌜i ∉ I⌝ ∗ 1:[PrVar 𝔄i i] ∗ proph_constr (PrVar 𝔄i i) P.
Proof.
  iIntros (Hw ?) "#PC". iDestruct (proph_ctx_inv with "PC") as "#?". iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  case (exist_fresh (I ∪ dom (S 𝔄i) ∪ dom (M 𝔄i)))
    => [i /not_elem_of_union [/not_elem_of_union [? /not_elem_of_dom EqNone]
      /not_elem_of_dom EqNoneC]].
  set ξ := PrVar 𝔄i i. set S' := add_line ξ (fitem 1) S.
  set M' := add_cline ξ P M.
  iMod (own_update _ _ (● S' ⋅ ◯ line ξ (fitem 1)) with "●S") as "[●S' ξ]".
  { by apply auth_update_alloc,
      discrete_fun_insert_local_update, alloc_singleton_local_update. }
  iMod (own_update _ _ (● M' ⋅ ◯ cline ξ P) with "●M") as "[●M' #Cξ]".
  { apply auth_update_alloc, discrete_fun_insert_local_update, alloc_singleton_local_update;
      [done|]. done. }
  iModIntro. iSplitL "●S' ●M'"; last first.
  { iModIntro. iExists i. iSplit; [done|]. iFrame "ξ Cξ". }
  iModIntro. iExists S', M'. iFrame "●S' ●M'". iPureIntro. exists L, (ProphCst ξ P :: Cl).
  split; [done|]. split; [by apply proph_sim_fresh|]. split; [by apply proph_csim_add|].
  apply (proph_cinv_add L Cl ξ P w); [|by eapply proph_csim_none|done|done].
  by apply (proph_sim_none_res S).
Qed.

(** A fresh variable without constraint. *)
Lemma proph_intro 𝔄i (I: gset positive) E :
  ↑prophN ⊆ E →
  proph_ctx ={E}=∗ ∃i, ⌜i ∉ I⌝ ∗ 1:[PrVar 𝔄i i] ∗ proph_constr (PrVar 𝔄i i) (λ _, True%type).
Proof. iIntros (?) "P". by iApply (proph_intro_constr _ _ (λ _, True%type) inhabitant with "P"). Qed.

(** The constraint of a variable holds as an observation. *)
Lemma proph_constr_obs ξ P : proph_constr ξ P ⊢ ⟨π, P (π ξ)⟩.
Proof.
  iIntros "#C". iExists [], [ProphCst ξ P]. iSplit.
  - iPureIntro=> π _ /Forall_cons [? _]. done.
  - rewrite /= /proph_catom /=. iSplit; [done|]. by iSplit.
Qed.

Lemma proph_constr_agree ξ P Q : proph_constr ξ P -∗ proph_constr ξ Q -∗ ⌜P = Q⌝.
Proof.
  iIntros "P Q". iDestruct (own_valid_2 with "P Q") as %Val. iPureIntro.
  move: Val. rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid singleton_op singleton_valid.
  by move=> /to_agree_op_inv_L.
Qed.

(** Prophecy Resolution *)

Local Lemma proph_tok_out S L ξ q :
  S :~ L → own proph_name (● S) -∗ q:[ξ] -∗ ⌜ξ ∉ res L⌝.
Proof.
  move=> [SimA SimR]. iIntros "●S ξ".
  iDestruct (own_valid_2 with "●S ξ") as %ValBoth. iPureIntro.
  rewrite /res. move=> /elem_of_list_fmap [[[[𝔄i i] vπ] r] [/= ? In]]. subst ξ.
  move: ValBoth=> /auth_both_valid_discrete [Inc _].
  move/(discrete_fun_included_spec_1 _ _ 𝔄i) in Inc.
  rewrite /line discrete_fun_lookup_singleton /= in Inc.
  move: Inc=> /singleton_included_l [it [Eqv Inc]].
  have: Some it ≡ Some (ent_item vπ r).
  { rewrite -Eqv. destruct r as [ζl|]=>/=.
    - apply (SimR (PrVar 𝔄i i) ζl). by exists vπ.
    - by apply (SimA (PrVar 𝔄i i)). }
  move=> Eqit. apply (inj Some) in Eqit. move: Inc. rewrite Eqit.
  destruct r; by apply fitem_Cinr_included.
Qed.

Local Lemma proph_tok_ne ξ ζ q : 1:[ξ] -∗ q:[ζ] -∗ ⌜ξ ≠ ζ⌝.
Proof.
  iIntros "ξ ζ". iDestruct (own_valid_2 with "ξ ζ") as %ValBoth.
  iPureIntro=> ?. subst. move: ValBoth.
  rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid singleton_op singleton_valid -Cinl_op Cinl_valid.
  apply exclusive_l, _.
Qed.

(** Facts on the atoms of observations *)

Local Lemma proph_atom_in S L pli :
  S :~ L → own proph_name (● S) -∗ proph_atom pli -∗ ⌜(pli, None) ∈ L⌝.
Proof.
  iIntros (Sim) "●S ξvπ". destruct pli as [[𝔄i i] vπ]. set ξ := PrVar 𝔄i i.
  iDestruct (own_valid_2 with "●S ξvπ") as %ValBoth. iPureIntro.
  move: ValBoth=> /auth_both_valid_discrete [Inc Val].
  apply (proj1 Sim ξ vπ).
  move/(discrete_fun_included_spec_1 _ _ 𝔄i) in Inc.
  rewrite /line discrete_fun_lookup_singleton in Inc.
  move: Inc=> /singleton_included_l [it [Eqv Inc]]. rewrite Eqv. f_equiv.
  apply aitem_included; [|done]. by apply (lookup_valid_Some (S 𝔄i) i it); [apply Val|].
Qed.

Local Lemma proph_constr_lookup (M: proph_cst_smryUR) ξ P :
  own proph_cname (● M) -∗ proph_constr ξ P -∗
    ⌜M ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (to_agree (A:=leibnizO _) P)⌝.
Proof.
  iIntros "●M ξ". iDestruct (own_valid_2 with "●M ξ") as %ValBoth. iPureIntro.
  move: ValBoth=> /auth_both_valid_discrete [Inc Val].
  move/(discrete_fun_included_spec_1 _ _ ξ.(pv_ty)) in Inc.
  rewrite /cline discrete_fun_lookup_singleton in Inc.
  move: Inc=> /singleton_included_l [it [Eqv Inc]]. rewrite Eqv. f_equiv.
  have ?: ✓ it by apply (lookup_valid_Some (M ξ.(pv_ty)) ξ.(pv_id)); [apply Val|].
  move: Inc=> /Some_included [Eq|Inc]; [by rewrite Eq|]. symmetry. by apply agree_valid_included.
Qed.

Local Lemma proph_constr_in (M: proph_cst_smryUR) Cl ξ P :
  proph_csim M Cl → own proph_cname (● M) -∗ proph_constr ξ P -∗ ⌜ProphCst ξ P ∈ Cl⌝.
Proof.
  iIntros (CSim) "●M ξ". iDestruct (proph_constr_lookup with "●M ξ") as %Eq.
  iPureIntro. by apply CSim.
Qed.

Local Lemma proph_obs_in S (M: proph_cst_smryUR) L Cl φπ :
  S :~ L → proph_csim M Cl → own proph_name (● S) -∗ own proph_cname (● M) -∗ .⟨φπ⟩ -∗
  ⌜∃ L' Cl', (∀ π, π ◁ L' → π ⊨ Cl' → φπ π) ∧ (∀ it, it ∈ L' → it ∈ resd L) ∧
    (∀ c, c ∈ Cl' → c ∈ Cl)⌝.
Proof.
  iIntros (Sim CSim) "●S ●M (%L' & %Cl' & %J & #L' & #Cl')".
  iAssert ⌜∀ it, it ∈ L' → it ∈ resd L⌝%I as %?.
  { iIntros (it In). iDestruct (big_sepL_elem_of with "L'") as "A"; [done|].
    iDestruct (proph_atom_in with "●S A") as %?; [done|]. iPureIntro. by apply elem_of_resd. }
  iAssert ⌜∀ c, c ∈ Cl' → c ∈ Cl⌝%I as %?.
  { iIntros ([ξ P] In). iDestruct (big_sepL_elem_of with "Cl'") as "A"; [done|].
    by iDestruct (proph_constr_in with "●M A") as %?. }
  iPureIntro. by exists L', Cl'.
Qed.

(** Resolution: the value must satisfy the constraint of the variable, as an observation. *)
Lemma proph_resolve P E ξ vπ ζl C : ↑prophN ⊆ E → vπ ./ ζl →
  (∀ ζ, ⌜ζ ∈ ζl⌝ → P -∗ ∃ q, q:[ζ]) -∗
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ 1:[ξ] -∗ P ={E}=∗ ⟨π, π ξ = vπ π⟩ ∗ P.
Proof.
  iIntros (? Dep) "P→ #PC #Cξ #Obs ξ P".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_tok_out with "●S ξ") as %Outξ; [done|].
  iAssert ⌜∀ζ, ζ ∈ ζl → ζ ∉ ξ :: res L⌝%I as %Outζl.
  { iIntros (??). iDestruct ("P→" with "[//] P") as (?) "ζ".
    iDestruct (proph_tok_ne with "ξ ζ") as %?.
    iDestruct (proph_tok_out with "●S ζ") as %?; [done|].
    iPureIntro. rewrite not_elem_of_cons. split; [by apply not_eq_sym|done]. }
  iDestruct (proph_obs_in with "●S ●M Obs") as %(L' & Cl' & J & InL & InC); [done..|].
  iDestruct (proph_constr_in with "●M Cξ") as %InCξ; [done|].
  set S' := add_line ξ (aitem vπ) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (aitem vπ)) with "●S ξ")
    as "[●S' #?]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitL "●S' ●M"; last first.
  { iModIntro. iFrame "P". iExists [.{ξ := vπ}], []. rewrite big_sepL_singleton /=.
    iSplitR; [|by iFrame "#"]. iPureIntro=> ? Sat _. by inversion Sat. }
  iModIntro. iExists S', M. iFrame "●S' ●M". iPureIntro.
  have Dep': vπ ./~ ξ :: res L.
  { move=> ?? Eqv. apply Dep => ? /Outζl ?. by apply Eqv. }
  exists ((.{ξ := vπ}, None) :: L), Cl. split; [by split_and!|].
  split; [by apply (proph_sim_cons S L ξ vπ None)|]. split; [done|].
  by apply (proph_cinv_resolve L Cl L' Cl' ξ C vπ).
Qed.

Lemma proph_resolve_toks E ξ vπ ζl q C : ↑prophN ⊆ E → vπ ./ ζl →
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ 1:[ξ] -∗ q:+[ζl] ={E}=∗
    ⟨π, π ξ = vπ π⟩ ∗ q:+[ζl].
Proof.
  iIntros (??). iApply proph_resolve=>//. iIntros (??) "ζl". iExists _.
  by iApply (big_sepL_elem_of with "ζl").
Qed.

(** Resolution Reservations *)

Global Instance proph_reserved_timeless ξ ζl : Timeless (proph_reserved ξ ζl) := _.

Lemma proph_reserved_tok_excl ξ ζl q : proph_reserved ξ ζl -∗ q:[ξ] -∗ False.
Proof.
  iIntros "ξ ξ'". iDestruct (own_valid_2 with "ξ ξ'") as %ValBoth. iPureIntro.
  move: ValBoth. rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid singleton_op singleton_valid.
  apply exclusive_l, _.
Qed.

Lemma proph_reserved_excl ξ ζl ζl' :
  proph_reserved ξ ζl -∗ proph_reserved ξ ζl' -∗ False.
Proof.
  iIntros "ξ ξ'". iDestruct (own_valid_2 with "ξ ξ'") as %ValBoth. iPureIntro.
  move: ValBoth. rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid singleton_op singleton_valid.
  apply exclusive_l, _.
Qed.

Local Lemma proph_reserved_lookup S ξ ζl :
  own proph_name (● S) -∗ proph_reserved ξ ζl -∗
    ⌜S ξ.(pv_ty) !! ξ.(pv_id) ≡ Some (ritem ζl)⌝.
Proof.
  iIntros "●S ξ". iDestruct (own_valid_2 with "●S ξ") as %ValBoth. iPureIntro.
  move: ValBoth=> /auth_both_valid_discrete [Inc Val].
  move/(discrete_fun_included_spec_1 _ _ ξ.(pv_ty)) in Inc.
  rewrite /line discrete_fun_lookup_singleton in Inc.
  move: Inc=> /singleton_included_l [it [Eqv Inc]]. rewrite Eqv. f_equiv.
  have ?: ✓ it by apply (lookup_valid_Some (S ξ.(pv_ty)) ξ.(pv_id)); [apply Val|].
  symmetry. by apply: Some_included_exclusive.
Qed.

(** Unresolved variables are not resolved, nor reserved, in the log *)
Local Lemma proph_toks_out S L P ζl :
  S :~ L → (∀ ζ, ⌜ζ ∈ ζl⌝ → P -∗ ∃ q, q:[ζ]) -∗ own proph_name (● S) -∗ P -∗
    ⌜∀ζ, ζ ∈ ζl → ζ ∉ res L⌝.
Proof.
  iIntros (Sim) "P→ ●S P". iIntros (??).
  iDestruct ("P→" with "[//] P") as (?) "ζ". by iApply (proph_tok_out with "●S ζ").
Qed.

Lemma proph_reserve E ξ ζl q : ↑prophN ⊆ E →
  proph_ctx -∗ 1:[ξ] -∗ q:+[ζl] ={E}=∗ proph_reserved ξ ζl ∗ q:+[ζl].
Proof.
  iIntros (?) "#PC ξ ζl".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_tok_out with "●S ξ") as %Outξ; [done|].
  iAssert ⌜∀ζ, ζ ∈ ζl → ζ ∉ ξ :: res L⌝%I as %Outζl.
  { iIntros (ζ ?). iDestruct (big_sepL_elem_of with "ζl") as "ζ"; [done|].
    iDestruct (proph_tok_ne with "ξ ζ") as %?.
    iDestruct (proph_tok_out with "●S ζ") as %?; [done|].
    iPureIntro. rewrite not_elem_of_cons. split; [by apply not_eq_sym|done]. }
  set S' := add_line ξ (ritem ζl) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (ritem ζl)) with "●S ξ")
    as "[●S' ξ]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitL "●S' ●M"; [|by iFrame].
  iModIntro. iExists S', M. iFrame "●S' ●M". iPureIntro.
  exists ((.{ξ := λ _, inhabitant}, Some ζl) :: L), Cl. split.
  { split; [done|]. split; [by move=> ???|]. by split. }
  split; [by apply (proph_sim_cons S L ξ (λ _, inhabitant) (Some ζl))|]. split; [done|].
  by apply (proph_cinv_skip L).
Qed.

Lemma proph_unreserve E ξ ζl : ↑prophN ⊆ E →
  proph_ctx -∗ proph_reserved ξ ζl ={E}=∗ 1:[ξ].
Proof.
  iIntros (?) "#PC ξ".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_reserved_lookup with "●S ξ") as %Eqv.
  have [vπ In] := proj1 (proj2 Sim ξ ζl) Eqv.
  destruct (elem_of_list_split _ _ In) as [L1 [L2 Eq]].
  subst L. set S' := add_line ξ (fitem 1) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (fitem 1)) with "●S ξ")
    as "[●S' ξ]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitL "●S' ●M"; [|done].
  iModIntro. iExists S', M. iFrame "●S' ●M". iPureIntro.
  exists (L1 ++ L2), Cl. split; [by eapply proph_log_ok_delete|].
  split; [apply: proph_sim_delete; [done|];
    by apply (proph_log_ok_unique L1 (.{ξ := vπ}, Some ζl) L2)|]. split; [done|].
  apply (proph_cinv_skip (L1 ++ (.{ξ := vπ}, Some ζl) :: L2)); [|done].
  move=> ??. by rewrite !proph_modify_app.
Qed.

Lemma proph_reserve_extend E ξ ζl ζl' q : ↑prophN ⊆ E →
  proph_ctx -∗ proph_reserved ξ ζl -∗ q:+[ζl'] ={E}=∗
    proph_reserved ξ (ζl ++ ζl') ∗ q:+[ζl'].
Proof.
  iIntros (?) "#PC ξ ζl'".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_reserved_lookup with "●S ξ") as %Eqv.
  have [vπ In] := proj1 (proj2 Sim ξ ζl) Eqv.
  destruct (elem_of_list_split _ _ In) as [L1 [L2 Eq]].
  subst L. iDestruct (proph_toks_out _ _ _ ζl' with "[] ●S ζl'") as %Outζl'; [done| |].
  { iIntros (??) "ζl'". iExists _. by iApply (big_sepL_elem_of with "ζl'"). }
  set S' := add_line ξ (ritem (ζl ++ ζl')) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (ritem (ζl ++ ζl'))) with "●S ξ")
    as "[●S' ξ]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitL "●S' ●M"; [|by iFrame].
  iModIntro. iExists S', M. iFrame "●S' ●M". iPureIntro.
  have [? [? [Rsv ?]]] := proph_log_ok_suffix L1 _ Ok.
  exists (L1 ++ (.{ξ := vπ}, Some (ζl ++ ζl')) :: L2), Cl. split.
  { apply (proph_log_ok_replace L1 (.{ξ := vπ}, Some ζl)); [done| |done].
    split; [done|]. split; [done|]. split; [|done].
    move=> ζ /elem_of_app [/Rsv //|/Outζl' Out]. rewrite res_app_cons in Out.
    set_solver. }
  split; [apply (proph_sim_replace S L1 L2 ξ vπ (Some ζl) vπ (Some (ζl ++ ζl'))); [done|];
    by apply (proph_log_ok_unique L1 (.{ξ := vπ}, Some ζl) L2)|]. split; [done|].
  apply (proph_cinv_skip (L1 ++ (.{ξ := vπ}, Some ζl) :: L2)); [|done].
  move=> ??. by rewrite !proph_modify_app.
Qed.

Lemma proph_resolve_reserved_gen P E ξ vπ ζl ηl C : ↑prophN ⊆ E → vπ ./ ζl ++ ηl →
  (∀ η, ⌜η ∈ ηl⌝ → P -∗ ∃ q, q:[η]) -∗
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ proph_reserved ξ ζl -∗ P ={E}=∗
    ⟨π, π ξ = vπ π⟩ ∗ P.
Proof.
  iIntros (? Dep) "P→ #PC #Cξ #Obs ξ P".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_reserved_lookup with "●S ξ") as %Eqv.
  have [wπ In] := proj1 (proj2 Sim ξ ζl) Eqv.
  destruct (elem_of_list_split _ _ In) as [L1 [L2 Eq]].
  subst L. iDestruct (proph_toks_out with "P→ ●S P") as %Outηl; [done|].
  iDestruct (proph_obs_in with "●S ●M Obs") as %(L' & Cl' & J & InL & InC); [done..|].
  iDestruct (proph_constr_in with "●M Cξ") as %InCξ; [done|].
  set S' := add_line ξ (aitem vπ) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (aitem vπ)) with "●S ξ")
    as "[●S' #?]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitL "●S' ●M"; last first.
  { iModIntro. iFrame "P". iExists [.{ξ := vπ}], []. rewrite big_sepL_singleton /=.
    iSplitR; [|by iFrame "#"]. iPureIntro=> ? Sat _. by inversion Sat. }
  iModIntro. iExists S', M. iFrame "●S' ●M". iPureIntro.
  have [? [? [Rsv ?]]] := proph_log_ok_suffix L1 _ Ok.
  have Dep': vπ ./~ ξ :: res L2.
  { move=> ?? Eqv'. apply Dep=> ζ /elem_of_app [/Rsv ?|/Outηl Out]; apply Eqv'; [done|].
    rewrite res_app_cons in Out. set_solver. }
  exists (L1 ++ (.{ξ := vπ}, None) :: L2), Cl. split.
  { apply (proph_log_ok_replace L1 (.{ξ := wπ}, Some ζl)); [done| |done].
    split; [done|]. by split. }
  split; [apply (proph_sim_replace S L1 L2 ξ wπ (Some ζl) vπ None); [done|];
    by apply (proph_log_ok_unique L1 (.{ξ := wπ}, Some ζl) L2)|]. split; [done|].
  by apply (proph_cinv_resolve_rsv L1 L2 Cl L' Cl' ξ C wπ ζl vπ).
Qed.

Lemma proph_resolve_reserved E ξ vπ ζl ηl q C : ↑prophN ⊆ E → vπ ./ ζl ++ ηl →
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ proph_reserved ξ ζl -∗ q:+[ηl] ={E}=∗
    ⟨π, π ξ = vπ π⟩ ∗ q:+[ηl].
Proof.
  iIntros (??). iApply proph_resolve_reserved_gen=>//. iIntros (??) "ηl". iExists _.
  by iApply (big_sepL_elem_of with "ηl").
Qed.

(** ** Resolution with the prophecy invariant opened alongside a token guard

    Leaf lets us open the prophecy guard together with a guard for tokens, giving their
    conjunction. [proph_open_split] turns this into separate ownership of the
    authoritative prophecy summary together with a conjunction "view" of the tokens
    ([proph_inv_open]), in which any number of resolutions can be performed
    ([proph_resolve_open], [proph_resolve_reserved_open]). The authoritative constraint
    summary is never changed by resolutions, so it stays inside the view. *)

(** Keep a pure consequence of a hypothesis without consuming it. *)
Lemma keep_pure (P: iProp Σ) (φ: Prop) : (P ⊢ ⌜φ⌝) → P ⊢ ⌜φ⌝ ∗ P.
Proof. intros H. apply (bi.pure_elim φ); [done|]. intros. iIntros "$". done. Qed.

Local Lemma proph_toks_own q ζl : ζl ≠ [] →
  q:+[ζl] ⊣⊢ own proph_name (◯ ([^op list] ζ ∈ ζl, line ζ (fitem q))).
Proof.
  intros ?. rewrite -(big_opL_own _ (λ _ ζ, ◯ line ζ (fitem q))) //.
  f_equiv. by rewrite (big_opL_commute auth_frag).
Qed.

(** The prophecy invariant, opened together with the view [q:+[ζl] ∧ B]. *)
Definition proph_inv_open q ζl (B: iProp Σ) : iProp Σ :=
  ∃ S M, ⌜∃ L Cl, .✓ L ∧ S :~ L ∧ proph_csim M Cl ∧ proph_cinv L Cl⌝ ∗
    own proph_name (● S) ∗ (q:+[ζl] ∧ (own proph_cname (● M) ∗ B)).

Lemma proph_open_split q ζl (B: iProp Σ) :
  (q:+[ζl] ∧ (proph_inv ∗ B)) ⊢ proph_inv_open q ζl B.
Proof.
  rewrite /proph_inv /proph_inv_open. do 2 setoid_rewrite bi.sep_exist_r.
  do 2 setoid_rewrite bi.and_exist_l.
  iIntros "H". iDestruct "H" as (S M) "H".
  iExists S, M.
  iDestruct (keep_pure _ (∃ L Cl, .✓ L ∧ S :~ L ∧ proph_csim M Cl ∧ proph_cinv L Cl)
    with "H") as "[%HL H]".
  { iIntros "[_ [[% _] _]]". done. }
  iSplitR; [done|].
  destruct (decide (ζl = [])) as [->|Hne].
  { iDestruct "H" as "[_ [[_ [●S ●M]] B]]". iFrame "●S". iSplit; [done|]. iFrame. }
  rewrite proph_toks_own //.
  iAssert (own proph_name (◯ ([^op list] ζ ∈ ζl, line ζ (fitem q)))
    ∧ (own proph_name (● S) ∗ (own proph_cname (● M) ∗ B)))%I with "[H]" as "H".
  { iSplit; [iDestruct "H" as "[$ _]"|iDestruct "H" as "[_ [[_ [$ $]] $]]"]. }
  iDestruct (andsep_to_sepand_ucmra with "H") as "[●S H]"; first apply auth_frag_disjointness.
  iFrame "●S H".
Qed.

Lemma proph_open_close q ζl (B: iProp Σ) : proph_inv_open q ζl B ⊢ proph_inv ∗ B.
Proof.
  iIntros "(%S & %M & %HL & ●S & X)". iDestruct "X" as "[_ [●M B]]". iFrame "B".
  iExists S, M. by iFrame.
Qed.

Local Lemma proph_open_toks_out S L ζl q (B: iProp Σ) ξ :
  S :~ L → own proph_name (● S) -∗ (q:+[ζl] ∧ B) -∗ 1:[ξ] -∗
    ⌜∀ζ, ζ ∈ ζl → ζ ∉ ξ :: res L⌝.
Proof.
  iIntros (Sim) "●S X ξ". iIntros (ζ Hin). iDestruct "X" as "[X _]".
  iDestruct (big_sepL_elem_of with "X") as "ζ"; first done.
  iDestruct (proph_tok_ne with "ξ ζ") as %?.
  iDestruct (proph_tok_out with "●S ζ") as %?; first done.
  iPureIntro. rewrite not_elem_of_cons. split; [by apply not_eq_sym|done].
Qed.

Lemma proph_resolve_open ξ vπ ζl q (B: iProp Σ) C : vπ ./ ζl →
  proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ proph_inv_open q ζl B -∗ 1:[ξ] ==∗
    ⟨π, π ξ = vπ π⟩ ∗ proph_inv_open q ζl B.
Proof.
  iIntros (Dep) "#Cξ #Obs (%S & %M & (%L & %Cl & %Ok & %Sim & %CSim & %CI) & ●S & X) ξ".
  iCombine "●S ξ X" as "H".
  iDestruct (keep_pure _ (∀ζ, ζ ∈ ζl → ζ ∉ ξ :: res L) with "H") as "[%Outζl (●S & ξ & X)]".
  { iIntros "(●S & ξ & X)". iApply (proph_open_toks_out with "●S X ξ"). done. }
  iCombine "●S X Cξ Obs" as "H".
  iDestruct (keep_pure _ ((∃ L' Cl', (∀ π, π ◁ L' → π ⊨ Cl' → C (vπ π)) ∧
      (∀ it, it ∈ L' → it ∈ resd L) ∧ (∀ c, c ∈ Cl' → c ∈ Cl)) ∧ ProphCst ξ C ∈ Cl)
    with "H") as "[%HM (●S & X & _ & _)]".
  { iIntros "(●S & [_ [●M _]] & #Cξ & #Obs)".
    iDestruct (proph_obs_in with "●S ●M Obs") as %?; [done..|].
    iDestruct (proph_constr_in with "●M Cξ") as %?; [done|]. done. }
  destruct HM as [(L' & Cl' & J & InL & InC) InCξ].
  iDestruct (proph_tok_out with "●S ξ") as %Outξ; [done|].
  set S' := add_line ξ (aitem vπ) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (aitem vπ)) with "●S ξ") as "[●S' #Hξ]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitR.
  { iExists [.{ξ := vπ}], []. rewrite big_sepL_singleton /=.
    iSplitR; [|by iFrame "#"]. iPureIntro=> ? Sat _. by inversion Sat. }
  iExists S', M. iFrame "●S' X". iPureIntro.
  have Dep': vπ ./~ ξ :: res L.
  { move=> ?? Eqv. apply Dep => ? /Outζl ?. by apply Eqv. }
  exists ((.{ξ := vπ}, None) :: L), Cl. split; [by split_and!|].
  split; [by apply (proph_sim_cons S L ξ vπ None)|]. split; [done|].
  by apply (proph_cinv_resolve L Cl L' Cl' ξ C vπ).
Qed.

Lemma proph_resolve_reserved_open ξ vπ ζl ηl q (B: iProp Σ) C : vπ ./ ζl ++ ηl →
  proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ proph_inv_open q ηl B -∗ proph_reserved ξ ζl ==∗
    ⟨π, π ξ = vπ π⟩ ∗ proph_inv_open q ηl B.
Proof.
  iIntros (Dep) "#Cξ #Obs (%S & %M & (%L & %Cl & %Ok & %Sim & %CSim & %CI) & ●S & X) ξ".
  iDestruct (proph_reserved_lookup with "●S ξ") as %Eqv.
  have [wπ In] := proj1 (proj2 Sim ξ ζl) Eqv.
  destruct (elem_of_list_split _ _ In) as [L1 [L2 Eq]].
  subst L. iCombine "●S X Cξ Obs" as "H".
  iDestruct (keep_pure _ ((∀ζ, ζ ∈ ηl → ζ ∉ res (L1 ++ (.{ξ := wπ}, Some ζl) :: L2)) ∧
      (∃ L' Cl', (∀ π, π ◁ L' → π ⊨ Cl' → C (vπ π)) ∧
        (∀ it, it ∈ L' → it ∈ resd (L1 ++ (.{ξ := wπ}, Some ζl) :: L2)) ∧
        (∀ c, c ∈ Cl' → c ∈ Cl)) ∧ ProphCst ξ C ∈ Cl)
    with "H") as "[%HM (●S & X & _ & _)]".
  { iIntros "(●S & X & #Cξ & #Obs)". iSplit; [|iSplit].
    - iIntros (ζ Hin). iDestruct "X" as "[X _]".
      iDestruct (big_sepL_elem_of with "X") as "ζ"; first done.
      by iDestruct (proph_tok_out with "●S ζ") as %?.
    - iDestruct "X" as "[_ [●M _]]". by iDestruct (proph_obs_in with "●S ●M Obs") as %?.
    - iDestruct "X" as "[_ [●M _]]". by iDestruct (proph_constr_in with "●M Cξ") as %?. }
  destruct HM as (Outηl & (L' & Cl' & J & InL & InC) & InCξ).
  set S' := add_line ξ (aitem vπ) S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (aitem vπ)) with "●S ξ")
    as "[●S' #?]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
      singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitR.
  { iExists [.{ξ := vπ}], []. rewrite big_sepL_singleton /=.
    iSplitR; [|by iFrame "#"]. iPureIntro=> ? Sat _. by inversion Sat. }
  iExists S', M. iFrame "●S' X". iPureIntro.
  have [? [? [Rsv ?]]] := proph_log_ok_suffix L1 _ Ok.
  have Dep': vπ ./~ ξ :: res L2.
  { move=> ?? Eqv'. apply Dep=> ζ /elem_of_app [/Rsv ?|/Outηl Out]; apply Eqv'; [done|].
    rewrite res_app_cons in Out. set_solver. }
  exists (L1 ++ (.{ξ := vπ}, None) :: L2), Cl. split.
  { apply (proph_log_ok_replace L1 (.{ξ := wπ}, Some ζl)); [done| |done].
    split; [done|]. by split. }
  split; [apply (proph_sim_replace S L1 L2 ξ wπ (Some ζl) vπ None); [done|];
    by apply (proph_log_ok_unique L1 (.{ξ := wπ}, Some ζl) L2)|]. split; [done|].
  by apply (proph_cinv_resolve_rsv L1 L2 Cl L' Cl' ξ C wπ ζl vπ).
Qed.

(** Open the prophecy invariant together with a guard [G &&{F; n}&&> q:+[ζl]] for tokens. *)
Lemma proph_open_with_guard E F n G ζl q :
  ↑prophN ⊆ F → F ⊆ E →
  proph_ctx -∗ (G &&{F; n}&&> q:+[ζl]) -∗ G ={E, E∖F}=∗ ∃ T,
    ▷^n ◇ proph_inv_open q ζl (▷ proph_inv -∗ T) ∗ (T ={E∖F, E}=∗ G).
Proof.
  iIntros (HpF HFE) "#PC #Gt G".
  iAssert (G &&{F; n}&&> ▷ proph_inv)%I as "#Gp".
  { iApply (lguards_weaken_later _ _ _ 0 n); first lia.
    iApply (guards_weaken_mask (↑prophN)); first done.
    iApply (guards_transitive with "[] PC"). iApply guards_true. }
  iMod (lguards_open_two_simultaneously G (▷ proph_inv) (q:+[ζl]) E F n HFE
    with "Gp Gt G") as (T) "(T & Tinv & Ttok & Back)".
  iModIntro. iExists T. iFrame "Back".
  iAssert (▷^n ((◇ q:+[ζl]) ∧ (◇ (proph_inv ∗ (▷ proph_inv -∗ T)))))%I
    with "[T Tinv Ttok]" as "X".
  { iSplit.
    - iDestruct ("Ttok" with "T") as "H". iNext. iMod "H" as "[$ _]".
    - iDestruct ("Tinv" with "T") as "H". iNext. iMod "H" as "[>Inv B]". iModIntro.
      iFrame. }
  iNext. rewrite -bi.except_0_and. iMod "X" as "X". iModIntro.
  by iApply proph_open_split.
Qed.

(** Prophecy resolution where the tokens for the dependencies are only available
    through a guard [G &&{F; n}&&> q:+[ζl]]. The guard may itself use the prophecy
    invariant; this is handled by opening both together. *)
Lemma proph_resolve_guarded_later E F n G ξ vπ ζl q C :
  ↑prophN ⊆ F → F ⊆ E → vπ ./ ζl →
  proph_ctx -∗ (G &&{F; n}&&> q:+[ζl]) -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ 1:[ξ] -∗
    G ={E, E∖F}=∗ ▷^n |={E∖F, E}=> ⟨π, π ξ = vπ π⟩ ∗ G.
Proof.
  iIntros (HpF HFE Dep) "#PC #Gt #Cξ #Obs ξ G".
  iMod (proph_open_with_guard with "PC Gt G") as (T) "[X Back]"; [done..|].
  iModIntro. iNext. iMod "X" as "X".
  iMod (proph_resolve_open with "Cξ Obs X ξ") as "[$ X]"; first done.
  iDestruct (proph_open_close with "X") as "[Inv Tback]".
  iDestruct ("Tback" with "[Inv]") as "T"; first by iNext.
  by iApply ("Back" with "T").
Qed.

Lemma proph_resolve_guarded E F n G ξ vπ ζl q C :
  ↑prophN ⊆ F → F ⊆ E → vπ ./ ζl →
  proph_ctx -∗ (G &&{F; n}&&> q:+[ζl]) -∗ £ n -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗
    1:[ξ] -∗ G ={E}=∗ ⟨π, π ξ = vπ π⟩ ∗ G.
Proof.
  iIntros (???) "#PC #Gt £ #Cξ #Obs ξ G".
  iMod (proph_resolve_guarded_later with "PC Gt Cξ Obs ξ G") as "J"; [done..|].
  by iApply (lc_fupd_add_laterN with "£ J").
Qed.

(** As [proph_resolve_guarded_later], for a reserved variable: only the tokens for the
    remaining dependencies [ηl] need to be reachable through the guard. *)
Lemma proph_resolve_reserved_guarded_later E F n G ξ vπ ζl ηl q C :
  ↑prophN ⊆ F → F ⊆ E → vπ ./ ζl ++ ηl →
  proph_ctx -∗ (G &&{F; n}&&> q:+[ηl]) -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗
    proph_reserved ξ ζl -∗ G ={E, E∖F}=∗ ▷^n |={E∖F, E}=> ⟨π, π ξ = vπ π⟩ ∗ G.
Proof.
  iIntros (HpF HFE Dep) "#PC #Gt #Cξ #Obs ξ G".
  iMod (proph_open_with_guard with "PC Gt G") as (T) "[X Back]"; [done..|].
  iModIntro. iNext. iMod "X" as "X".
  iMod (proph_resolve_reserved_open with "Cξ Obs X ξ") as "[$ X]"; first done.
  iDestruct (proph_open_close with "X") as "[Inv Tback]".
  iDestruct ("Tback" with "[Inv]") as "T"; first by iNext.
  by iApply ("Back" with "T").
Qed.

(** Manipulating Prophecy Observations *)

Implicit Type φπ ψπ: proph Prop.

Lemma proph_obs_true φπ : (∀π, φπ π) → ⊢ ⟨π, φπ π⟩.
Proof. move=> ?. iExists [], []. iSplit; [by iPureIntro|by iSplit]. Qed.

Lemma proph_obs_impl φπ ψπ : (∀π, φπ π → ψπ π) → .⟨φπ⟩ ⊢ .⟨ψπ⟩.
Proof. move=> Imp. by apply proph_obs_mono=> ??; apply Imp. Qed.

Lemma proph_obs_eq φπ ψπ : (∀π, φπ π = ψπ π) → .⟨φπ⟩ ⊢ .⟨ψπ⟩.
Proof. move=> Eq. apply proph_obs_impl=> ?. by rewrite Eq. Qed.

Lemma proph_obs_and φπ ψπ : .⟨φπ⟩ -∗ .⟨ψπ⟩ -∗ ⟨π, φπ π ∧ ψπ π⟩.
Proof.
  iIntros "(%L & %Cl & %Toφπ & L & C) (%L' & %Cl' & %Toψπ & L' & C')".
  iExists (L ++ L'), (Cl ++ Cl'). iFrame "L L' C C'".
  iPureIntro=> ? /Forall_app[??] /Forall_app[??]. split; by [apply Toφπ|apply Toψπ].
Qed.

Global Instance proph_obs_from_sep φπ ψπ : FromSep ⟨π, φπ π ∧ ψπ π⟩ .⟨φπ⟩ .⟨ψπ⟩.
Proof. rewrite /FromSep. iIntros "#[??]". by iApply proph_obs_and. Qed.

Global Instance proph_obs_combine_sep_as φπ ψπ : CombineSepAs .⟨φπ⟩ .⟨ψπ⟩ ⟨π, φπ π ∧ ψπ π⟩.
Proof. rewrite /CombineSepAs. iIntros "#[??]". by iApply proph_obs_and. Qed.

Lemma proph_obs_sat E φπ :
  ↑prophN ⊆ E → proph_ctx -∗ .⟨φπ⟩ ={E}=∗ ⌜∃π₀, φπ π₀⌝.
Proof.
  iIntros "% #PC #Obs".
  iDestruct (proph_ctx_inv with "PC") as "#?".
  iInv prophN as (S M) ">[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_obs_in with "●S ●M Obs") as %(L' & Cl' & J & InL & InC); [done..|].
  have [ND [Inh _]] := CI. have [π Sat] := proph_cst_base Cl ND Inh.
  iModIntro. iSplitL; last first.
  { iPureIntro. exists (π ! L). by apply (proph_obs_at L Cl L' Cl'). }
  iModIntro. iExists S, M. iFrame "●S ●M". iPureIntro. by exists L, Cl.
Qed.

Lemma proph_obs_false E φπ :
  ↑prophN ⊆ E → (∀π, ¬ φπ π) → proph_ctx -∗ .⟨φπ⟩ ={E}=∗ False.
Proof.
  iIntros (? Neg) "PROPH Obs".
  iMod (proph_obs_sat with "PROPH Obs") as %[? Ex]; [done|]. by apply Neg in Ex.
Qed.

(** Satisfiability of an observation, given the (opened) prophecy invariant. *)
Lemma proph_inv_obs_sat φπ : proph_inv -∗ .⟨φπ⟩ -∗ ⌜∃π₀, φπ π₀⌝.
Proof.
  iIntros "Inv #Obs". iDestruct "Inv" as (S M) "[(%L & %Cl & %Ok & %Sim & %CSim & %CI) [●S ●M]]".
  iDestruct (proph_obs_in with "●S ●M Obs") as %(L' & Cl' & J & InL & InC); [done..|].
  have [ND [Inh _]] := CI. have [π Sat] := proph_cst_base Cl ND Inh.
  iPureIntro. exists (π ! L). by apply (proph_obs_at L Cl L' Cl').
Qed.

Lemma proph_ctx_guard : proph_ctx ⊢ True &&{↑prophN}&&> ▷ proph_inv.
Proof. done. Qed.

(** An unsatisfiable observation guards [False]. This lets guards (which cannot perform
    fancy updates) use prophecy observations. *)
Lemma proph_obs_false_guard φπ :
  (∀π, ¬ φπ π) → proph_ctx ⊢ (.⟨φπ⟩ &&{↑prophN}&&> False).
Proof.
  iIntros (Neg) "#PC".
  iDestruct (guards_true (↑prophN) .⟨φπ⟩ 0) as "G1".
  iDestruct (guards_transitive with "G1 PC") as "G2".
  iDestruct (guards_pers_lhs_to_rhs (↑prophN) 0 .⟨φπ⟩ (▷ proph_inv) .⟨φπ⟩ _
    (reflexivity _) with "G2") as "G3".
  iApply (guards_transitive with "G3").
  iApply lguards_equiv_except0. iSplit.
  - iIntros "!> [>Inv Obs]". iDestruct (proph_inv_obs_sat with "Inv Obs") as %[? Ex].
    by apply Neg in Ex.
  - iIntros "!> []".
Qed.

Lemma proph_tok_point_prop q ξ : factoring_props.point_prop q:[ξ].
  apply factoring_props.point_prop_own.
Qed.


Lemma proph_tokl_point_prop q ξl : factoring_props.point_prop q:+[ξl].
  induction ξl.
   - apply factoring_props.point_prop_True.
   - apply factoring_props.point_prop_sep; last by trivial.
     apply proph_tok_point_prop.
Qed.

Local Lemma frag_incl_lemma (a b c : proph_smryUR) :
(∀ z, ✓z → a ≼ z → b ≼ z → c ≼ z) →
∀ z, ✓z → ◯ a ≼ z → ◯ b ≼ z → ◯ c ≼ z.
Proof.
  intros Hz z Hvalz az bz.
  destruct z as [authz fragz].
  assert (a ≼ fragz) as Hincla.
  { destruct az as [[authk fragk] az]. exists fragk. inversion az. done. }
  assert (b ≼ fragz) as Hinclb.
  { destruct bz as [[authk fragk] bz]. exists fragk. inversion bz. done. }
  assert (✓ fragz) as Hvalz'. {
    rewrite cmra_valid_validN. intros n.
    destruct authz as [[dq p]|].
      - destruct Hvalz as [H1 H2].
        destruct (H2 n) as [ax [H4 H5]]. 
        apply (auth_view_rel_raw_valid _ _ _ _ H5).
      - destruct (Hvalz n) as [ax H4]. 
        apply (auth_view_rel_raw_valid _ _ _ _ H4).
  }
  destruct (Hz fragz Hvalz' Hincla Hinclb) as [d Hz1].
  exists (View authz d). rewrite Hz1. destruct authz; done.
Qed.

Local Lemma val_lemma 𝔄i x :
    ✓ (Some (@fitem 𝔄i 1) ⋅ x) →
    Some (@fitem 𝔄i 1) ⋅ x = Some (@fitem 𝔄i 1).
Proof.
  destruct x as [[| |] | ]; try done. intros Ha. exfalso.
  unfold "✓", cmra_valid, optionR, proph_itemR, option_valid_instance, "⋅", cmra_op, option_op_instance, union_with, option_union_with, fitem, "✓", cmra_valid, csumR, csum_valid_instance, "⋅", cmra_op, csum_op_instance in Ha.  
  generalize Ha. apply exclusive_l, _.
Qed.

Local Lemma eq_none_lemma {𝔄i} (x : proph_itemR 𝔄i) a :
  a = None → Some x ≡ Some x ⋅ a ⋅ None.
Proof.
  intros Heq. subst a. done.
Qed.

Lemma proph_tok_list_and ξ ζl :
    ξ ∉ ζl → 1:[ξ] ∧ 1:+[ζl] ⊢ 1:[ξ] ∗ 1:+[ζl].
Proof.
    destruct (decide (ζl = [])) as [->|Hn].
      - iIntros (Hnotin) "[$ _]". done.
      - unfold proph_tok. setoid_rewrite <- big_opL_own; trivial.
        intros Hnotin. rewrite <- own_op.
        apply and_own_discrete_ucmra_specific. intros z Hvalz Hincl1 Hincl2.
        
        setoid_rewrite <- big_opL_auth_frag.
        setoid_rewrite <- big_opL_auth_frag in Hincl2.
        eapply (frag_incl_lemma _ _ _ _ z Hvalz Hincl1 Hincl2). Unshelve.
        clear Hvalz. clear  Hincl1. clear Hincl2. clear z.
        intros z Hvalz Hincl1 Hincl2. simpl.
        
        destruct Hincl2 as [b2 Hincl2].
        exists ((discrete_fun_insert (pv_ty ξ) (delete (pv_id ξ) (b2 (pv_ty ξ))) b2)).
        
        destruct Hincl1 as [b1 Hincl1]. 
        
        intros xty.
        destruct (decide (xty = pv_ty ξ)) as [->|Hno].
         + intros xid. destruct (decide (xid = pv_id ξ)) as [->|Hno2].
           * do 2 (rewrite discrete_fun_lookup_op). rewrite lookup_op.
             rewrite lookup_op. rewrite discrete_fun_lookup_insert.
             rewrite lookup_delete.
             rewrite (Hincl1 (pv_ty ξ)).
             rewrite lookup_op. unfold line. rewrite discrete_fun_lookup_singleton.
             rewrite lookup_singleton.
             assert (✓(Some (fitem 1) ⋅ b1 (pv_ty ξ) !! pv_id ξ)). {
                setoid_rewrite Hincl1 in Hvalz.
                have H1 := Hvalz (pv_ty ξ) (pv_id ξ). rewrite lookup_op in H1.
                unfold line in H1. rewrite discrete_fun_lookup_singleton in H1.
                rewrite lookup_singleton in H1. apply H1.
             }
             rewrite val_lemma; trivial.
             apply eq_none_lemma. generalize Hnotin.
             clear Hn. clear Hnotin. clear H. clear Hincl2. clear b2. clear Hincl1.
             clear b1. clear Hvalz. clear z.
             induction ζl; first done. intros Ha. rewrite not_elem_of_cons in Ha.
             destruct Ha as [Hne Hnotin].
             rewrite big_opL_cons. rewrite lookup_op. rewrite IHζl; trivial.
             destruct (decide (pv_ty ξ = pv_ty a)) as [He | Hn].
               -- rewrite He. rewrite discrete_fun_lookup_singleton.
                  destruct (decide (pv_id ξ = pv_id a)) as [He2 | Hn2].
                   ++ exfalso. apply Hne. destruct ξ, a. f_equal; trivial.
                   ++ rewrite lookup_singleton_ne; done.
               -- rewrite discrete_fun_lookup_singleton_ne; done.
          * do 2 (rewrite discrete_fun_lookup_op). rewrite lookup_op.
            rewrite discrete_fun_lookup_insert.
            rewrite lookup_delete_ne; last done.
            rewrite (Hincl2 (pv_ty ξ)).
            rewrite lookup_op. unfold line.
            rewrite discrete_fun_lookup_singleton.
            rewrite lookup_op. rewrite lookup_singleton_ne; last done.
            rewrite left_id. done.
       + do 2 (rewrite discrete_fun_lookup_op).
         rewrite discrete_fun_lookup_insert_ne; last done.
         unfold line. rewrite discrete_fun_lookup_singleton_ne; last done.
         rewrite left_id. rewrite (Hincl2 xty). rewrite discrete_fun_lookup_op. done.
  Qed.
End proph.

Global Opaque proph_ctx proph_tok proph_obs proph_reserved proph_constr.

(** * Prophecy Equalizer *)

(** A prophecy equalizer [uπ :== vπ] says that [uπ = vπ] can be established once [vπ] is,
    as an observation, a function [wπ] of variables known to be unresolved. It is either an
    observation, or the prophecy context together with a _resolution procedure_
    [proph_eqz_res].

    The resolution procedure is parameterized by reusable resolvers (for an owned token
    [1:[ξ]], and for a reservation [proph_reserved ξ ζl]) acting on an abstract resource
    [R]. This abstracts over how the dependency tokens are available: they can be owned
    ([proph_eqz_use_toks]), or only reachable through a guard, in which case the guard and
    the prophecy invariant are opened once and [R] is the opened state
    ([proph_eqz_use_guarded]). The target [wπ] is only equal to [vπ] as an observation
    (some of the variables of [vπ] may be resolved already, [wπ] is [vπ] with them replaced
    by their values). *)
Definition proph_eqz_res `{!invGS Σ, !prophG Σ} {A} (uπ vπ: proph A) : iProp Σ :=
  ∀E ξl (R: iProp Σ) (wπ: proph A), ⌜wπ ./ ξl⌝ -∗ ⟨π, vπ π = wπ π⟩ -∗
    □ (∀ξ wπ C, ⌜wπ ./ ξl⌝ -∗ proph_constr ξ C -∗ ⟨π, C (wπ π)⟩ -∗ 1:[ξ] -∗ R ={E}=∗
        ⟨π, π ξ = wπ π⟩ ∗ R) -∗
    □ (∀ξ ζl wπ C, ⌜wπ ./ ζl ++ ξl⌝ -∗ proph_constr ξ C -∗ ⟨π, C (wπ π)⟩ -∗
        proph_reserved ξ ζl -∗ R ={E}=∗ ⟨π, π ξ = wπ π⟩ ∗ R) -∗
    R ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ R.

Definition proph_eqz `{!invGS Σ, !prophG Σ} {A} (uπ vπ: proph A) : iProp Σ :=
  ⟨π, uπ π = vπ π⟩ ∨ (proph_ctx ∗ proph_eqz_res uπ vπ).

Notation "uπ :== vπ" := (proph_eqz uπ vπ) (at level 70, format "uπ  :==  vπ") : bi_scope.

Section proph_eqz.
Context `{!invGS Σ, !prophG Σ}.

Global Instance proph_eqz_proper {A} :
  Proper (pointwise_relation _ (=) ==> pointwise_relation _ (=) ==> (⊣⊢)) (@proph_eqz _ _ _ A).
Proof.
  move=> u u' Eu v v' Ev.
  have ->: u = u' by apply functional_extensionality.
  have ->: v = v' by apply functional_extensionality.
  done.
Qed.

Local Lemma proph_eqz_res_obs {A} (uπ vπ: proph A) :
  ⟨π, uπ π = vπ π⟩ -∗ proph_eqz_res uπ vπ.
Proof. iIntros "#O" (E ξl R wπ ?) "_ _ _ R". by iFrame "O R". Qed.

(** Bring two equalizers into a common form. *)
Local Lemma proph_eqz_join {A B} (uπ vπ: proph A) (uπ' vπ': proph B) :
  uπ :== vπ -∗ uπ' :== vπ' -∗
    (⟨π, uπ π = vπ π⟩ ∗ ⟨π, uπ' π = vπ' π⟩) ∨
    (proph_ctx ∗ proph_eqz_res uπ vπ ∗ proph_eqz_res uπ' vπ').
Proof.
  iIntros "[O1|[#PC R1]] [O2|[#PC' R2]]".
  - iLeft. iFrame.
  - iRight. iFrame "PC' R2". by iApply proph_eqz_res_obs.
  - iRight. iFrame "PC R1". by iApply proph_eqz_res_obs.
  - iRight. iFrame "PC R1 R2".
Qed.

Local Lemma proph_dep_app_r {A} (vπ: proph A) ζl ξl : vπ ./ ξl → vπ ./ ζl ++ ξl.
Proof. move=> Dep ?? Eqv. apply Dep=> ??. apply Eqv. set_solver. Qed.

(** ** Using Prophecy Equalizers *)

(** At a target [wπ], equal to [vπ] as an observation. *)
Lemma proph_eqz_use_toks_obs {A} (uπ vπ wπ: proph A) E ξl q :
  ↑prophN ⊆ E → wπ ./ ξl →
  ⟨π, vπ π = wπ π⟩ -∗ uπ :== vπ -∗ q:+[ξl] ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ q:+[ξl].
Proof.
  iIntros (??) "#Ow [O|[#PC Res]] ξl"; [by iFrame|].
  iApply ("Res" with "[//] Ow [] [] ξl").
  - iIntros "!>" (ξ wπ' C ?) "C O ξ ξl". by iApply (proph_resolve_toks with "PC C O ξ ξl").
  - iIntros "!>" (ξ ζl wπ' C ?) "C O ξ ξl".
    by iApply (proph_resolve_reserved with "PC C O ξ ξl").
Qed.

Lemma proph_eqz_use_toks {A} (uπ vπ: proph A) E ξl q :
  ↑prophN ⊆ E → vπ ./ ξl →
  uπ :== vπ -∗ q:+[ξl] ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ q:+[ξl].
Proof.
  iIntros (??). iApply (proph_eqz_use_toks_obs _ _ vπ); [done|done|].
  by iApply proph_obs_true.
Qed.

(** An equalizer with a constant right-hand side gives an observation (no tokens are
    needed). *)
Lemma proph_eqz_const_obs {A} (uπ: proph A) (c: A) E :
  ↑prophN ⊆ E → uπ :== (λ _, c) ={E}=∗ ⟨π, uπ π = c⟩.
Proof.
  iIntros (?) "Eqz".
  iMod (proph_eqz_use_toks _ _ E [] 1%Qp with "Eqz [//]") as "[$ _]"; [done| |done].
  by intros ?? _.
Qed.

Lemma proph_eqz_use_guarded_obs {A} (uπ vπ wπ: proph A) E F n G ξl q :
  ↑prophN ⊆ F → F ⊆ E → wπ ./ ξl →
  ⟨π, vπ π = wπ π⟩ -∗
  (G &&{F; n}&&> q:+[ξl]) -∗ £ n -∗ uπ :== vπ -∗ G ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ G.
Proof.
  iIntros (HpF HFE Dep) "#Ow #Gt £ [O|[#PC Res]] G"; [by iFrame|].
  iMod (proph_open_with_guard with "PC Gt G") as (T) "[X Back]"; [done..|].
  iMod (lc_fupd_elim_laterN with "£ X") as ">X".
  iMod ("Res" $! (E∖F) ξl (proph_inv_open q ξl (▷ proph_inv -∗ T))%I
    with "[//] Ow [] [] X") as "[$ X]".
  { iIntros "!>" (ξ wπ' C ?) "C O ξ X".
    by iMod (proph_resolve_open with "C O X ξ") as "[$ $]". }
  { iIntros "!>" (ξ ζl wπ' C ?) "C O ξ X".
    by iMod (proph_resolve_reserved_open with "C O X ξ") as "[$ $]". }
  iDestruct (proph_open_close with "X") as "[Inv Tback]".
  iDestruct ("Tback" with "[Inv]") as "T"; first by iNext.
  by iApply ("Back" with "T").
Qed.

Lemma proph_eqz_use_guarded {A} (uπ vπ: proph A) E F n G ξl q :
  ↑prophN ⊆ F → F ⊆ E → vπ ./ ξl →
  (G &&{F; n}&&> q:+[ξl]) -∗ £ n -∗ uπ :== vπ -∗ G ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ G.
Proof.
  iIntros (???). iApply (proph_eqz_use_guarded_obs _ _ vπ); [done..|].
  by iApply proph_obs_true.
Qed.

(** ** Constructing Prophecy Equalizers *)

Lemma proph_eqz_token ξ vπ C :
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ 1:[ξ] -∗ (.$ ξ) :== vπ.
Proof.
  iIntros "#PC #C #Obs ξ". iRight. iFrame "PC".
  iIntros (E ξl R wπ ?) "#Ow #Res _ R".
  iMod ("Res" with "[//] C [] ξ R") as "[O $]".
  { iCombine "Obs Ow" as "O". iApply (proph_obs_impl with "O")=> π [? <-] //. }
  iModIntro. iCombine "O Ow" as "O". iApply (proph_obs_impl with "O")=> π [-> ->] //.
Qed.

(** A reservation for [ξ] yields an equalizer for [ξ]. *)
Lemma proph_eqz_reserved ξ ζl vπ C :
  proph_ctx -∗ proph_constr ξ C -∗ ⟨π, C (vπ π)⟩ -∗ proph_reserved ξ ζl -∗ (.$ ξ) :== vπ.
Proof.
  iIntros "#PC #C #Obs ξ". iRight. iFrame "PC".
  iIntros (E ξl R wπ ?) "#Ow _ #Res R".
  iMod ("Res" with "[%] C [] ξ R") as "[O $]"; [by apply proph_dep_app_r| |].
  { iCombine "Obs Ow" as "O". iApply (proph_obs_impl with "O")=> π [? <-] //. }
  iModIntro. iCombine "O Ow" as "O". iApply (proph_obs_impl with "O")=> π [-> ->] //.
Qed.

Lemma proph_eqz_obs {A} (uπ vπ: proph A) : ⟨π, uπ π = vπ π⟩ -∗ uπ :== vπ.
Proof. iIntros "O". by iLeft. Qed.

Lemma proph_eqz_refl {A} (vπ: proph A) : ⊢ vπ :== vπ.
Proof. iApply proph_eqz_obs. by iApply proph_obs_true. Qed.

(** General ways to derive an equalizer from one or two others. The right-hand side of the
    given equalizer is a function [h] of the right-hand side of the derived one, so that a
    target of the derived equalizer gives one of the given equalizer. *)
Lemma proph_eqz_combine1 {A B} (uπ₁ vπ₁: proph A) (uπ vπ: proph B) (h: B → A) :
  (∀π, vπ₁ π = h (vπ π)) → (∀π, uπ₁ π = vπ₁ π → uπ π = vπ π) →
  uπ₁ :== vπ₁ -∗ uπ :== vπ.
Proof.
  intros Hd Hi. iIntros "[O|[#PC Res]]".
  - iLeft. iApply (proph_obs_impl with "O"). apply Hi.
  - iRight. iFrame "PC". iIntros (E ξl R wπ Dep) "#Ow #Rv #Rr R".
    iMod ("Res" $! _ _ _ (h ∘ wπ) with "[%] [] Rv Rr R") as "[O $]".
    { by apply proph_dep_constr. }
    { iApply (proph_obs_impl with "Ow")=> π /= <-. apply Hd. }
    iModIntro. iApply (proph_obs_impl with "O"). apply Hi.
Qed.

Lemma proph_eqz_combine2 {A B C} (uπ₁ vπ₁: proph A) (uπ₂ vπ₂: proph B) (uπ vπ: proph C)
    (h₁: C → A) (h₂: C → B) :
  (∀π, vπ₁ π = h₁ (vπ π)) → (∀π, vπ₂ π = h₂ (vπ π)) →
  (∀π, uπ₁ π = vπ₁ π → uπ₂ π = vπ₂ π → uπ π = vπ π) →
  uπ₁ :== vπ₁ -∗ uπ₂ :== vπ₂ -∗ uπ :== vπ.
Proof.
  intros Hd1 Hd2 Hi. iIntros "E1 E2".
  iDestruct (proph_eqz_join with "E1 E2") as "[[O1 O2]|(#PC & R1 & R2)]".
  - iLeft. iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O"). intros π [??].
    by apply Hi.
  - iRight. iFrame "PC". iIntros (E ξl R wπ Dep) "#Ow #Rv #Rr R".
    iMod ("R1" $! _ _ _ (h₁ ∘ wπ) with "[%] [] Rv Rr R") as "[O1 R]".
    { by apply proph_dep_constr. }
    { iApply (proph_obs_impl with "Ow")=> π /= <-. apply Hd1. }
    iMod ("R2" $! _ _ _ (h₂ ∘ wπ) with "[%] [] Rv Rr R") as "[O2 $]".
    { by apply proph_dep_constr. }
    { iApply (proph_obs_impl with "Ow")=> π /= <-. apply Hd2. }
    iModIntro. iCombine "O1 O2" as "O". iApply (proph_obs_impl with "O"). intros π [??].
    by apply Hi.
Qed.

Lemma proph_eqz_modify {A} (uπ uπ' vπ: proph A) :
  ⟨π, uπ' π = uπ π⟩ -∗ uπ :== vπ -∗ uπ' :== vπ.
Proof.
  iIntros "#O [O'|[#PC Res]]".
  - iLeft. iDestruct (proph_obs_and with "O O'") as "O''".
    iApply (proph_obs_impl with "O''"). intros π [H1 H2]. by rewrite H1.
  - iRight. iFrame "PC". iIntros (E ξl R wπ Dep) "#Ow #Rv #Rr R".
    iMod ("Res" with "[//] Ow Rv Rr R") as "[O' $]".
    iModIntro. iDestruct (proph_obs_and with "O O'") as "O''".
    iApply (proph_obs_impl with "O''"). intros π [H1 H2]. by rewrite H1.
Qed.

(** An equalizer through a map [f] with a left inverse [g]. *)
Lemma proph_eqz_constr {A B} (f: A → B) (g: B → A) uπ vπ :
  (∀ a, g (f a) = a) → uπ :== vπ -∗ f ∘ uπ :== f ∘ vπ.
Proof.
  intros Hg. apply (proph_eqz_combine1 _ _ _ _ g); [move=> ? /=; by rewrite Hg|].
  move=> ? /=. by intros ->.
Qed.

Lemma proph_eqz_constr2 {A B C} (f: A → B → C) (g₁: C → A) (g₂: C → B) uπ uπ' vπ vπ' :
  (∀ a b, g₁ (f a b) = a) → (∀ a b, g₂ (f a b) = b) →
  uπ :== vπ -∗ uπ' :== vπ' -∗ f ∘ uπ ⊛ uπ' :== f ∘ vπ ⊛ vπ'.
Proof.
  intros H1 H2. apply (proph_eqz_combine2 _ _ _ _ _ _ g₁ g₂).
  - move=> ? /=. by rewrite H1.
  - move=> ? /=. by rewrite H2.
  - move=> ?/=. by intros -> ->.
Qed.

Lemma proph_eqz_pair {A B} (uπ vπ: proph A) (uπ' vπ': proph B) :
  uπ :== vπ -∗ uπ' :== vπ' -∗ (λ π, (uπ π, uπ' π)) :== (λ π, (vπ π, vπ' π)).
Proof. iApply (proph_eqz_constr2 pair fst snd); done. Qed.

Lemma proph_eqz_eq {A} (uπ uπ' vπ vπ': proph A) :
  uπ = uπ' → vπ = vπ' → uπ :== vπ -∗ uπ' :== vπ'.
Proof. iIntros (->->) "$". Qed.

Lemma proph_eqz_prod {A B} (uπ vπ: proph (A * B)) :
  fst ∘ uπ :== fst ∘ vπ -∗ snd ∘ uπ :== snd ∘ vπ -∗ uπ :== vπ.
Proof.
  iIntros "Eqz Eqz'". iDestruct (proph_eqz_pair with "Eqz Eqz'") as "E".
  iApply (proph_eqz_eq with "E"); apply functional_extensionality=> π /=;
    by rewrite -surjective_pairing.
Qed.

(** Map an equalizer through an arbitrary function [f], given a left inverse [g] of [f] on
    the values of the right-hand side. *)
Lemma proph_eqz_constr_refl {A B} (f: A → B) (g: B → A) (uπ vπ: proph A) :
  (∀ π, g (f (vπ π)) = vπ π) → uπ :== vπ -∗ f ∘ uπ :== f ∘ vπ.
Proof.
  intros Hg. apply (proph_eqz_combine1 _ _ _ _ g); [move=> ? /=; by rewrite Hg|].
  move=> ?/=. by intros ->.
Qed.

(** Project out the first component of an equalizer whose right-hand side
    has a constant second component. *)
Lemma proph_eqz_fst_const {A B} (uπ: proph (A * B)) (wπ: proph A) (k: B) :
  uπ :== (λ π, (wπ π, k)) -∗ fst ∘ uπ :== wπ.
Proof.
  apply (proph_eqz_combine1 _ _ _ _ (λ a, (a, k))); [done|].
  intros π. rewrite /= => ->. done.
Qed.

End proph_eqz.

Global Opaque proph_eqz proph_eqz_res.
