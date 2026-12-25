From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout programs value_ctx.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type union.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Union values: [MkUnion] ([design_docs/unions.md], §5.1)

Separate from [union.v], which [ltype.v] imports and which must not depend on [programs] or
[value_ctx]. *)

Section union_mk.
  Context `{!typeG Σ}.

  (** [MkUnion] (MiniRust's [ValueExpr::Union], U-8) of a field without cells: the union of
      field [i], whose ownership is that of the field. *)
  Local Lemma type_mk_union_nocell_instr {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) p E L I :
    NoCell (𝔄l !!ₗ i) →
    typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
      (λ v, +[v ◁ᵥ union_ty UL tyl])
      (λ post '-[a], post -[(ucanon UL 𝔄l i a, ponly i (Some a))]).
  Proof.
    iIntros (Hnc tid post mask iκs [a []]) "_ _ _ _ _ _ $$ [p _] Obs".
    wp_bind p. iApply (wp_val_own with "p"). iIntros (w) "Own".
    rewrite val_own_nocell. iDestruct "Own" as (w' d [[= <-] Hw]) "[⧖ Gho]".
    rewrite -ty_val_eq in Hw.
    rewrite /union_mty /ul_mty. wp_pure _.
    { split; [apply union_fields_lookup|]. by eapply syn_val_wf. }
    iExists -[(ucanon UL 𝔄l i a, ponly i (Some a))]. iSplitR "Obs".
    - iSplit; [|done]. iExists _. iSplit; [by rewrite eval_path_of_val|].
      have Hu := syn_val_ucanon UL 𝔄l i a w Hw.
      iExists _, d, _. iSplit.
      { iPureIntro. split; [done|]. apply ty_fval_val. rewrite -ty_val_eq. exact Hu. }
      iFrame "⧖". iSplitR; [|by iApply union_ty_own_ponly].
      iApply val_cells_intro; [apply ty_mty_wf|]. rewrite -ty_mty_eq. exact (syn_val_wf _ _ _ Hu).
    - iApply proph_obs_impl; [|done]=> π. by apply.
  Qed.

  (** [MkUnion] of a field whose value may have cells: the cells of the value travel with
      the union value ([val_cells_union]). The chunks of the union value are the canonical
      fancy bytes of the field over [Uninit] ([ucanon_f]): for a value with a MiniRust
      value, the plain canonical bytes ([ucanon], [ucanon_f_val]). *)
  Local Lemma type_mk_union_cell_instr {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) p E L I :
    typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
      (λ v, +[v ◁ᵥ union_ty UL tyl])
      (λ post '-[a], post -[(ucanon_f UL 𝔄l i a, ponly i (Some a))]).
  Proof.
    iIntros (tid post mask iκs [a []]) "_ _ _ _ _ _ $$ [p _] Obs".
    wp_bind p. iApply (wp_val_own with "p"). iIntros (w) "Own".
    iDestruct "Own" as (w' d fv [[= <-] Hfv]) "(Hc & ⧖ & Gho)".
    rewrite -ty_fval_eq in Hfv. rewrite -ty_mty_eq.
    iDestruct (val_cells_wf with "Hc") as %Hw.
    iAssert (⌜fv_cells fv = [] → ∃ v, fv = fv_lift v ∧ val_wf (syn_mty (𝔄l !!ₗ i)) v⌝)%I as %Hlift.
    { iIntros (Hnc). iDestruct (val_cells_nodyn with "Hc") as %Hnd.
      destruct (syn_fval_nocells_lift a fv Hfv Hnc Hnd) as [v ->].
      iDestruct (val_cells_plain with "Hc") as %->. iPureIntro. by exists v. }
    rewrite /union_mty /ul_mty. wp_pure _.
    { split; [apply union_fields_lookup|done]. }
    iExists -[(ucanon_f UL 𝔄l i a, ponly i (Some a))]. iSplitR "Obs".
    - iSplit; [|done]. iExists _. iSplit; [by rewrite eval_path_of_val|].
      iExists _, d, (FVUnion (ucanon_f UL 𝔄l i a) (ucell_of (fin_to_nat i) fv)). iSplit.
      { iPureIntro. split; [done|]. rewrite -ty_fval_eq. by apply syn_fval_union_mk. }
      iFrame "⧖". iSplitL "Hc"; [|by iApply union_ty_own_ponly].
      rewrite -ty_mty_eq syn_mty_union /ucanon_f /syn_cfbytes Hfv /union_fchunks /union_chs.
      have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). destruct HL as (_ & Hwf & Hcov).
      iApply (val_cells_union with "Hc").
      + exact Hwf.
      + apply union_fields_lookup.
      + exact (Forall2_lookup_lr _ _ _ _ _ _ Hcov (union_lay_offsets_lookup UL 𝔄l i)
          (proj2 (list_lookup_fmap_Some _ _ _ _) (ex_intro _ _ (conj (llookup_lookup _ _) eq_refl)))).
      + intros Hnc. destruct (Hlift Hnc) as (v & -> & _). by exists v.
    - iApply proph_obs_impl; [|done]=> π. by apply.
  Qed.

  (** [MkUnion] (MiniRust's [ValueExpr::Union], U-8): the union of field [i], whose
      ownership is that of the field. For a field type without cells, the chunks of the union
      value are the plain canonical bytes of the field over [Uninit] ([ucanon]); otherwise
      the canonical fancy bytes of the field over [Uninit] ([ucanon_f]), and the cells of
      the value travel with the union value. *)
  Lemma type_mk_union_instr {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) p E L I :
    typed_instr E L I +[p ◁ᵥ tyl +!! i] (MkUnion (syn_mty (unionₛ UL 𝔄l)) i p)
      (λ v, +[v ◁ᵥ union_ty UL tyl])
      (λ post '-[a], post -[(if syn_nocell (𝔄l !!ₗ i) then ucanon UL 𝔄l i a else ucanon_f UL 𝔄l i a,
        ponly i (Some a))]).
  Proof.
    destruct (syn_nocell (𝔄l !!ₗ i)) eqn:Hnc.
    - apply type_mk_union_nocell_instr. by rewrite /NoCell Hnc.
    - apply type_mk_union_cell_instr.
  Qed.
End union_mk.
