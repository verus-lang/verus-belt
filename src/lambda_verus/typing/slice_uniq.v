(** * Unique borrows of slices

A unique borrow of a slice [&uniq{κ} (slice_ty ty)] is a fat pointer: the address and the
length of its referent. Its body holds the bytes of the referent at the value-dependent
MiniRust type ([rbytes]), at the metadata of the value at the creation of the borrow
([uniq_persγ]: the body is at [syn_pmeta x₀], the fixed length of §4.5 of
[design_docs/layout-meta-and-slices.md]), so the final value has the length of the current one.

- [type_unsize_uniq_instr]: a unique borrow of an array [&uniq [T; n]] gives one of the slice
  of its elements (the borrow is replaced by a fresh one, [uniq_body_transform_dep]: the map
  from the lists to the arrays needs a default for the lists of other lengths, so it is not
  injective; the final value of the slice borrow has the length [n]).
- [type_slice_len_uniq_instr]: the length is the metadata of the pointer.
- [uniq_bor_future_pmeta]: for any unique borrow in the context, the final value has the
  metadata of the current one (the constraint of its prophecy variable); its slice instance
  [uniq_bor_future_len]: the final value has the length of the current one.
- [uniq_bor_future_fbytes]: for a unique borrow of a type whose byte constraint is inhabited,
  the final bytes of the borrow are related to its final value ([pbrel],
  [design_docs/byte-prophecies.md]).
The borrow of an element at a runtime index ([&mut s[i]], [IndexMut::index_mut]) is not a rule
of its own: the slice borrow is a place ([slice_uniq_place.v]) whose element is borrowed with
the generic place rules (see [examples/slice_borrow.v]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice place_slice uniq_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout
  value_ctx int gmb_cells.
From lrust.lifetime Require Import lifetime_full.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Section slice_uniq.
  Context `{!typeG Σ}.

  (** The length of a unique borrow of a slice: the metadata of the reference. *)
  Lemma type_slice_len_uniq_instr {𝔄} κ (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ &uniq{κ} (slice_ty ty)] (Proj 1 p)
      (λ v, +[p ◁ᵥ &uniq{κ} (slice_ty ty); v ◁ᵥ int_ty usize])
      (λ post '-[a], post -[a; Z.of_nat (length (uniq_bor_current a))]).
  Proof.
    iIntros (tid post mask iκs [[[[[[l xs] ξi] d'] g'] idx] []]) "_ _ _ _ _ _ $ $ [p _] Obs".
    iDestruct (tctx_val_elim with "p") as (v Hp w D [-> Hw]) "[#⧖ Own]".
    have Hw0 := Hw. rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor_gen in Hw as (-> & Hl & Hn).
    simpl in Hn |- *.
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    eapply (tac_wp_pure []); [apply (pure_proj 1 [VPtr l; VInt (Z.of_nat (length xs))] (VInt (Z.of_nat (length xs))))|done|tc_solve|].
    simpl. iApply wp_value.
    iExists -[(l, xs, ξi, d', g', idx); Z.of_nat (length xs)]. iFrame "Obs".
    iSplitL "Own"; [|iSplitR; [|done]].
    - iApply (tctx_val_intro tid p (&uniq{κ} (slice_ty ty)) (l, xs, ξi, d', g', idx) _ D
        with "⧖ [Own]"); [done|exact Hw0|done].
    - rewrite tctx_val_val. iExists D. iFrame "⧖". iPureIntro. by apply int_ty_val.
  Qed.

  (** The array of the elements of a list of length [n], with the default [x] for the
      lists of other lengths. *)
  Lemma parray_set_vπ {𝔄} n (x₀: ~~(arrayₛ n 𝔄)) (ys: list (~~𝔄)) π :
    length ys = n →
    vπ (𝔄:=arrayₛ n 𝔄) (parray_set n x₀ ys) π =
      parray_set n (vπ (𝔄:=arrayₛ n 𝔄) x₀ π) (vπ (𝔄:=sliceₛ 𝔄) ys π).
  Proof. intros Hl. by rewrite /= pmap_parray_set. Qed.

  (** * The metadata of the final value of a unique borrow

      For a unique borrow [b] in the context (of any type), the final value has the metadata of
      the current one ([uniq_own_future_pmeta]: the constraint of the borrow's prophecy
      variable): the observation [sem_pmeta (uniq_bor_future b π) = syn_pmeta
      (uniq_bor_current b)] becomes a hypothesis of the continuation. It is stated here, rather
      than in [typing/uniq_bor.v], for [◁ᵥ] ([typing/value_ctx.v]). *)
  Lemma uniq_bor_future_pmeta {𝔄} E L κ (ty: type 𝔄) p :
    lctx_lft_alive E L κ →
    tctx_incl E L +[p ◁ᵥ &uniq{κ} ty] +[p ◁ᵥ &uniq{κ} ty]
      (λ post '-[b], λ mask π,
        sem_pmeta (uniq_bor_future b π) = syn_pmeta (uniq_bor_current b) → post -[b] mask π).
  Proof.
    intros Alive. split.
    { intros ?? Eq [b []] ??. apply forall_proper=> ?. by rewrite (Eq _ _). }
    iIntros (G tid [b []] mask post ?) "#LFT #LCNT _ _ E #Lguard G [T _] Obs".
    leaf_open "Lguard" with "G" as "[L Back]". { solve_ndisj. }
    iDestruct (Alive with "LCNT L E") as "#Alv".
    iMod ("Back" with "L") as "G".
    iDestruct (guards_transitive with "Lguard Alv") as "#Gk".
    iDestruct "T" as (v Hp w d fv Hw) "(Cells & ⧖ & Own)".
    iMod (uniq_own_future_pmeta with "LFT Gk G Own") as "(G & Own & Obs')"; [done..|].
    iModIntro. iExists -[b]. iFrame "G". iSplitL "Cells ⧖ Own".
    { iSplit; [|done]. iExists v. iSplit; [done|]. iExists w, d, fv. by iFrame. }
    iCombine "Obs Obs'" as "Obs". by iApply (proph_obs_impl with "Obs")=> π [Hf ?]; apply Hf.
  Qed.

  (** * The bytes of the final value of a unique borrow

      For a unique borrow [b] of a type whose byte constraint is inhabited at the metadata of
      its referent ([cbrel_inh]: any sized type of a value with bytes, e.g. an integer type,
      [cbrel_inh_int]), the final bytes of the borrow ([uniq_bor_fbytes]) are related to its
      final value ([pbrel], [uniq_own_future_fbytes]): the observation
      [pbrel (uniq_bor_future b π) (uniq_bor_fbytes b π)] becomes a hypothesis of the
      continuation. See [design_docs/byte-prophecies.md] and
      [typing/examples/uniq_fbytes.v]. *)
  Lemma uniq_bor_future_fbytes {𝔄} E L κ (ty: type 𝔄) p :
    lctx_lft_alive E L κ → (∀ x: ~~𝔄, cbrel_inh (𝔄:=𝔄) (syn_pmeta x)) →
    tctx_incl E L +[p ◁ᵥ &uniq{κ} ty] +[p ◁ᵥ &uniq{κ} ty]
      (λ post '-[b], λ mask π,
        pbrel (uniq_bor_future b π) (uniq_bor_fbytes b π) → post -[b] mask π).
  Proof.
    intros Alive Hinh. split.
    { intros ?? Eq [b []] ??. apply forall_proper=> ?. by rewrite (Eq _ _). }
    iIntros (G tid [b []] mask post ?) "#LFT #LCNT _ _ E #Lguard G [T _] Obs".
    leaf_open "Lguard" with "G" as "[L Back]". { solve_ndisj. }
    iDestruct (Alive with "LCNT L E") as "#Alv".
    iMod ("Back" with "L") as "G".
    iDestruct (guards_transitive with "Lguard Alv") as "#Gk".
    iDestruct "T" as (v Hp w d fv Hw) "(Cells & ⧖ & Own)".
    iMod (uniq_own_future_fbytes with "LFT Gk G Own") as "(G & Own & Obs')";
      [done..|apply Hinh|].
    iModIntro. iExists -[b]. iFrame "G". iSplitL "Cells ⧖ Own".
    { iSplit; [|done]. iExists v. iSplit; [done|]. iExists w, d, fv. by iFrame. }
    iCombine "Obs Obs'" as "Obs". by iApply (proph_obs_impl with "Obs")=> π [Hf ?]; apply Hf.
  Qed.

  (** The slice instance: the final value of a unique borrow of a slice has the length of the
      current one. *)
  Lemma uniq_bor_future_len {𝔄} E L κ (ty: type 𝔄) p :
    lctx_lft_alive E L κ →
    tctx_incl E L +[p ◁ᵥ &uniq{κ} (slice_ty ty)] +[p ◁ᵥ &uniq{κ} (slice_ty ty)]
      (λ post '-[b], λ mask π,
        length (uniq_bor_future b π) = length (uniq_bor_current b) → post -[b] mask π).
  Proof.
    intros Alive. eapply tctx_incl_impl; [by apply uniq_bor_future_pmeta|..].
    - intros post [b []] mask π H Eq. apply H. simpl in Eq. by injection Eq.
    - intros ?? Eq [b []] ??. apply forall_proper=> ?. by rewrite (Eq _ _).
  Qed.
End slice_uniq.
