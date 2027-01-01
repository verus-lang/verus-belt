(** * Unions: unfold and fold, field writes, the shared view

  The rules of [design_docs/union-counting.md] (§4) for a union place at the hole of a context
  [K] of a place rooted at a value ([p ◁ₗ pctx_plug K …]; the own-rooted forms
  [p ◁ₗown{n} …] are the instances at [POwn n K]). An unfolded union is
  [UnionLty UL tyl lts], with one optional child per field ([None]: the field is not valid);
  [uofty os] is the union whose valid fields are the leaves [OfTy u_j] of [os], and
  [uleaves tyl vm] the one whose valid fields are the leaves [OfTy (tyl +!! j)] at the fields
  [j] with [vm !! j = Some true]. In [Owned] mode a union of leaves and the leaf of its folded
  type are related at the backend of the hole by [union_uofty_unfold_b] and
  [union_uofty_fold_b] ([place_union_node.v]: the storage of the node is allocated with the
  bytes of the leaf, the fields hold tokens of their bytes); in [Uniq] mode (the whole referent
  of a unique borrow) the body of the borrow is switched between them. So:

  - (U) [type_unfold_vplace_union_instr]: unfold [OfTy (union_ty UL tyl)] into
    [UnionLty UL tyl (uleaves tyl vm)], if the valid entries of the value are those of [vm] (a
    spec precondition); the value does not change. The valid fields of [vm] that may embed
    cells must be apart from the other valid fields of [vm] ([uapart], computed).
  - (F) [type_fold_vplace_union_instr]: fold [UnionLty UL tyl (uofty os)] into
    [OfTy (union_ty UL (uftys tyl os))]; the value does not change.
  - (I) [type_union_invalidate_vplace_instr]: invalidate the cell-free valid field [j] of
    [UnionLty UL tyl (uleaves tyl vm)] (the result is [uleaves tyl (<[j:=false]> vm)]): its
    entry becomes [None]; the bytes stay and its ghost ownership is leaked. (IL)
    [type_union_invalidate_leaf_vplace_instr]: the same on the leaf [OfTy (union_ty UL tyl)].
    (V) [type_union_validate_leaf_vplace_instr]: validate the cell-free field [j] of the leaf
    at the bytes of its chunks (a transmute): entry [j] becomes a value valid at the chunks
    ([uvalid_at]), for a field type without ghost ownership; a field other than the one
    written is then read by (U) and the generic read.
    (I) at a node, [type_union_invalidate_node_vplace_instr]: invalidate the valid field [j] of
    any unfolded union [UnionLty UL tyl lts] whose child [j] is the cell-free leaf
    [OfTy (tyl +!! j)] (the other children are any places, e.g. a field with a shared-blocked
    part), outside the whole referent of a unique borrow ([pctx_uend K = None]).
  - (IL-c) [type_union_invalidate_leaf_cell_vplace_instr], (I-c)
    [type_union_invalidate_cell_vplace_instr]: invalidate the field [j] of the leaf or of a union
    of leaves, whose type may have cells, below no union field with valid siblings
    ([PctxUExcl K]; also below unique borrows): the cells of a valid entry [j] are moved out and
    leaked, the bytes of the field become [fb] ([ufield_forget]; written into the records above
    the hole, [pctx_bset]), and its entry becomes [None].
  - [type_write_union_field_instr]: write field [i] of a leaf [OfTy (union_ty UL tyl)] at any
    hole below no union field with valid siblings ([PctxUExcl K]; also below unique borrows): a
    typed store of the field (whose type may have cells); entry [i] becomes the written value
    and the others [None]. The valid entries other than [i] must be cell-free (a spec
    precondition); the cells of an old entry [i] are moved out and leaked.
  - (W0) [type_write_union_empty_instr]: write field [i] of an unfolded union of leaves (in
    particular of one with no valid field), with the premises of
    [type_write_union_field_instr]; the union becomes the union of the leaf of field [i] only.
    It folds the union, writes the leaf and unfolds it, in the one instruction of the write
    (the accesses are paid with the credits of its first step, [vplace_at_change_hole]).
  - [tctx_unfold_vplace_shr_union], [type_unfold_vplace_shr_union_instr]: below a shared
    reference, the view of a union is unfolded at some of its valid fields (a spec
    precondition; the other fields may be valid or not; the referent does not change); a field
    is then read by the generic read rule ([type_read_place_instr]);
    [tctx_fold_vplace_shr_union] (at the root) and [type_fold_vplace_union_instr] (at any hole):
    back.

  Writes, reads, moves and borrows of a field of an unfolded union are the generic rules at the
  hole of [K ∘ PUnionF]. *)

From Coq.Logic Require Import Classical_Prop.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own union place_union_node.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor
  bytes_layout value_ctx unit freeable_util place_puniq place_deep place_write place_pshr
  place_slice place_slice_uniq slice_uniq_place pbrel_nodes pctx_tree lty_wf bown_obs lty_forget
  place_res_view gmb_cells bown_frepr.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Unions of leaves *)

Section union_leaves.
  Context `{!typeG Σ}.

  (** The frozen bytes of a union whose valid entries have no cells are plain: the rest and
      the bytes of field [i]. *)
  Lemma bytes_frz_union_nocell_split {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) i x l B :
    uall_nocell (UL:=UL) x →
    bytes_frz ty l x B ⊢
      ∃ b1 bs b2, ⌜B = inr <$> (b1 ++ bs ++ b2)⌝ ∗ ⌜length bs = syn_bsize (𝔄l !!ₗ i)⌝ ∗
        ⌜x.1 = union_fchunks UL 𝔄l B⌝ ∗
        union_rest_at UL 𝔄l i l b1 b2 ∗ (l +ₗ union_offset UL 𝔄l i) ↦b bs.
  Proof.
    iIntros (Hall) "Fz". iDestruct (bytes_frz_union_chunks with "Fz") as %Hc.
    iDestruct "Fz" as (Hal R fv) "(Hfb & [(%Hl & %fv1 & %Hfv1 & %Hrep) [%HR %Hfv]] & _)".
    rewrite -ty_fval_eq in Hfv1. rewrite -ty_mty_eq in Hrep. rewrite ty_align_eq in Hal.
    destruct (union_frepr_chunks _ _ _ _ _ _ Hfv1 Hrep) as (_ & Hlen & _).
    have Hnc := union_frepr_nocells _ _ _ _ _ _ Hfv1 Hrep Hall. subst fv1.
    destruct (plain_inr B) as [BS ->]; [by apply (frepr_plain_of_nocells _ _ _ _ Hrep)|].
    rewrite gfbytes_bytes. rewrite length_fmap in Hlen.
    have Hb := union_offset_bound UL 𝔄l i.
    set o := union_offset UL 𝔄l i. set k := syn_bsize (𝔄l !!ₗ i).
    have L1 : length (take o BS) = o by rewrite length_take; lia.
    have L2 : length (take k (drop o BS)) = k by rewrite length_take length_drop; lia.
    have HBS : BS = take o BS ++ take k (drop o BS) ++ drop (o + k) BS.
    { by rewrite -drop_drop !take_drop. }
    rewrite {1}HBS !heap_mapsto_bytes_app L1 L2 shift_thin_ptr_assoc_nat.
    iDestruct "Hfb" as "(B1 & Bi & B2)".
    iExists (take o BS), (take k (drop o BS)), (drop (o + k) BS). rewrite -HBS.
    iFrame "Bi". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite /union_rest_at. iFrame "B1 B2". iPureIntro. split; [|done]. split; [done|].
    rewrite L1 length_drop. lia.
  Qed.

  (** The frozen bytes of a union whose valid entries other than [i] have no cells: the plain
      rest, and plain bytes at field [i] (the cells of entry [i], if it is valid, are moved out,
      [bytes_own_forget]; this needs the registry and a credit). The frozen bytes [fp] of the
      field are those of [B]. *)
  Lemma bytes_frz_union_forget_split {UL 𝔄l} (ty: type (unionₛ UL 𝔄l)) (i: fin (length 𝔄l))
      (tyi: type (𝔄l !!ₗ i)) x l B E :
    lazyE ∪ ↑gcellsN ⊆ E → uothers_nocell (UL:=UL) i x →
    gcells_ctx -∗ £ 1 -∗ bytes_frz ty l x B ={E}=∗
      ∃ b1 fp b2 bs, ⌜B = (inr <$> b1) ++ fp ++ (inr <$> b2)⌝ ∗
        ⌜length fp = syn_bsize (𝔄l !!ₗ i)⌝ ∗ ⌜length bs = syn_bsize (𝔄l !!ₗ i)⌝ ∗
        ⌜x.1 = union_fchunks UL 𝔄l B⌝ ∗
        union_rest_at UL 𝔄l i l b1 b2 ∗ (l +ₗ union_offset UL 𝔄l i) ↦b bs.
  Proof.
    iIntros (HE Hoth) "#GC £ Fz". destruct (x.2 -!! i) as [y|] eqn:Hy.
    - iDestruct (bytes_frz_union_split_exact' ty i tyi x y l B Hy Hoth with "Fz")
        as (b1 b2 fp ->) "(%Hc & Rest & Fi)".
      iDestruct (bytes_frz_length with "Fi") as %Hlfp.
      iMod (bytes_own_forget tyi with "GC £ [Fi]") as (bs) "[Hbs %Hlbs]"; [done| |].
      { rewrite bytes_own_frz. by iExists fp. }
      iModIntro. iExists b1, fp, b2, bs. rewrite ty_bsize_eq in Hlbs. by iFrame.
    - have Hall : uall_nocell (UL:=UL) x.
      { intros j [y' Hj]. destruct (decide (j = i)) as [->|Hne]; [by rewrite Hy in Hj|].
        apply Hoth; [done|by eexists]. }
      iDestruct (bytes_frz_union_nocell_split ty i x l B Hall with "Fz")
        as (b1 bs b2 -> Hlen Hc) "[Rest Hbs]".
      iModIntro. iExists b1, (inr <$> bs), b2, bs. iFrame "Rest Hbs". iPureIntro.
      rewrite length_fmap -!fmap_app. done.
  Qed.

  Lemma prfn_bpins_t_uin {UL 𝔄l} rc (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) t π :
    prfn_bpins_t (𝔄:=unionₛ UL 𝔄l) (inr (rc, uin_entries xs)) t π.
  Proof.
    cbn [prfn_bpins_t]. apply popt_all_offset_intro=> j a. rewrite uin_entries_lookup.
    destruct (xs -!! j); [|done]. intros [= <-]. apply prfn_bpins_t_in.
  Qed.

  (** The frozen bytes and the ghost part of a union value are its leaf at a byte tree. *)
  Lemma union_leaf_intro {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) fbs d g tid l :
    ty_gho_own T y d g tid ∗ bytes_frz T l y fbs ⊢
    bleaf (leaf_bown false 0 T PatLeaf) (inl (PlaceIn y)) (λ _, bt_leaf fbs) d g tid l.
  Proof.
    iIntros "[Gho B]". iExists (λ _, fbs). iSplit; [done|]. iExists y, fbs. iFrame. by iSplit.
  Qed.

  Lemma union_leaf_elim {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) tπ d g tid l :
    bleaf (leaf_bown false 0 T PatLeaf) (inl (PlaceIn y)) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ ty_gho_own T y d g tid ∗ bytes_frz T l y fbs.
  Proof.
    iIntros "(%bπ & %Ht & %y' & %fbs & -> & %Hb & B & Gho)". iExists fbs. iFrame.
    iPureIntro. intros π. by rewrite Ht Hb.
  Qed.

  (** ** Dropping an entry *)

  Lemma ucell_go_insert_none n ovs k :
    (∀ o, ovs !! k = Some (Some o) → ∃ fv, o = Some fv ∧ fv_cells fv = []) →
    ucell_go n (<[k:=None]> ovs) = ucell_go n ovs.
  Proof.
    induction ovs as [|oe ovs IH] in n, k |- *; [done|]. destruct k as [|k]; intros H.
    - destruct oe as [o|]; [|done]. destruct (H o eq_refl) as (fv & -> & Hc). simpl.
      by rewrite decide_True.
    - simpl. rewrite (IH (S n) k); [done|]. intros o Ho. by apply (H o).
  Qed.

  Lemma forallb_zip_insert {A B} (P: A * B → bool) (l: list A) (ovs: list B) k b :
    (∀ a, P (a, b) = true) → forallb P (zip l ovs) = true → forallb P (zip l (<[k:=b]> ovs)) = true.
  Proof.
    intros Hb. induction l as [|a l IH] in ovs, k |- *; [done|]. destruct ovs as [|o ovs]; [done|].
    destruct k as [|k]; simpl; rewrite !andb_true_iff; intros [H1 H2]; split; auto.
  Qed.

  (** A cell-free entry of a union with a fancy value can be dropped: the fancy value does not
      change. *)
  Lemma union_fval_insert_none UL ms cs ovs k :
    (∀ o, ovs !! k = Some (Some o) → ∃ fv, o = Some fv ∧ fv_cells fv = []) →
    is_Some (union_fval UL ms cs ovs) → union_fval UL ms cs (<[k:=None]> ovs) = union_fval UL ms cs ovs.
  Proof.
    intros Hk Hv. move: Hv. rewrite /union_fval /ucell_entries ucell_go_insert_none //.
    destruct (ucell_go 0 ovs) as [ces|]; cbn [mbind option_bind]; [|by intros []].
    destruct (union_fok UL ms cs ovs ces) eqn:Hok; [|by intros []]. intros _.
    enough (union_fok UL ms cs (<[k:=None]> ovs) ces = true) as -> by done.
    move: Hok. rewrite /union_fok. cbv zeta. rewrite !andb_true_iff. intros [[[Hsh Hent] Hlab] Hd].
    split_and!; try done. by apply forallb_zip_insert.
  Qed.

  Lemma plist_to_list_pmap_pset {A} {F: A → Type} {B} (h: ∀ X, F X → B) {Xl: list A}
      (xl: plist F Xl) i x :
    plist_to_list (pmap h (pset xl i x)) = <[fin_to_nat i := h _ x]> (plist_to_list (pmap h xl)).
  Proof.
    induction Xl as [|X Xl IH] in xl, i, x |- *; [inv_fin i|]. destruct xl as [x0 xl].
    inv_fin i; [done|]. intros j x. by rewrite /= IH.
  Qed.

  (** An entry whose value has no cells can be dropped: the fancy value does not change. *)
  Lemma syn_fval_union_pset_none_val {UL 𝔄l} cs (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) j :
    (∀ y fv, xs -!! j = Some y → syn_fval y = Some fv → fv_cells fv = []) →
    is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs)) →
    syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, pset xs j None) = syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs).
  Proof.
    intros Hn Hv. rewrite !syn_fval_union /union.uentries. cbn [fst snd].
    rewrite (plist_to_list_pmap_pset (λ X (o: option (~~X)),
      match o with Some y => Some (syn_fval y) | None => None end)).
    rewrite syn_fval_union /union.uentries in Hv. cbn [fst snd] in Hv.
    apply union_fval_insert_none; [|done].
    intros o Ho. destruct Hv as [fv Hfv]. apply union_fval_spec in Hfv as (ces & _ & Hces & _).
    destruct (ucell_go_some _ _ _ _ _ Hces Ho) as [fv0 ->]. exists fv0. split; [done|].
    move: Ho. rewrite plist_to_list_pmap_lookup. destruct (xs -!! j) as [y|] eqn:Hy; [|done].
    intros [= Hfy]. by apply (Hn y).
  Qed.

  Lemma syn_fval_union_pset_none {UL 𝔄l} cs (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) j :
    syn_nocell (𝔄l !!ₗ j) → is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs)) →
    syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, pset xs j None) = syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs).
  Proof.
    intros Hn. apply syn_fval_union_pset_none_val. intros y fv _. by apply syn_fval_nocell_cells.
  Qed.

  (** ** Forgetting the cells of a valid entry *)

  Lemma list_lookup_inserts_out {A} (l k: list A) i j :
    (j < i ∨ i + length k ≤ j)%nat → list_inserts i k l !! j = l !! j.
  Proof. intros [?|?]; [by apply list_lookup_inserts_lt|by apply list_lookup_inserts_ge]. Qed.

  Lemma list_slice_inserts_out {A} (l k: list A) i a m :
    (a + m ≤ i ∨ i + length k ≤ a)%nat → list_slice a m (list_inserts i k l) = list_slice a m l.
  Proof.
    intros Hap. apply list_eq=> p. rewrite !lookup_list_slice. case_decide; [|done].
    apply list_lookup_inserts_out. lia.
  Qed.

  Lemma list_inserts_split {A} (l k: list A) o :
    (o + length k ≤ length l)%nat →
    list_inserts o k l = take o l ++ k ++ drop (o + length k) l.
  Proof.
    intros Hl. rewrite -{1}(take_drop o l) -{1}(take_drop (length k) (drop o l)) drop_drop.
    rewrite -{1}(length_take_le l o); [|lia]. apply list_inserts_mid.
    rewrite length_take length_drop. lia.
  Qed.

  Lemma filter_Forall_id {A} (P: A → Prop) `{!∀ x, Decision (P x)} (l: list A) :
    Forall P l → filter P l = l.
  Proof. induction 1 as [|x l Hx _ IH]; [done|]. by rewrite filter_cons_True // IH. Qed.

  Lemma ucell_go_insert_none_filter n ovs k :
    (∀ o, ovs !! k = Some (Some o) → is_Some o) →
    ucell_go n (<[k:=None]> ovs) = filter (λ e: nat * FValue, e.1 ≠ (n + k)%nat) <$> ucell_go n ovs.
  Proof.
    have Hge : ∀ m ovs' ces, ucell_go (S m) ovs' = Some ces →
        filter (λ e: nat * FValue, e.1 ≠ m) ces = ces.
    { intros m ovs' ces (H1 & _)%ucell_go_spec. apply filter_Forall_id, Forall_lookup=> i e He.
      destruct (H1 i e He). lia. }
    induction ovs as [|oe ovs IH] in n, k |- *; intros Hk; [done|]. destruct k as [|k].
    - rewrite Nat.add_0_r. simpl. destruct oe as [[fv|]|]; simpl.
      + case_decide.
        * destruct (ucell_go (S n) ovs) eqn:E; simpl; [by rewrite (Hge _ _ _ E)|done].
        * destruct (ucell_go (S n) ovs) eqn:E; simpl; [|done].
          rewrite filter_cons_False; [by rewrite (Hge _ _ _ E)|]. simpl. by intros Hn.
      + by destruct (Hk None eq_refl).
      + destruct (ucell_go (S n) ovs) eqn:E; simpl; [by rewrite (Hge _ _ _ E)|done].
    - have Hk' : ∀ o, ovs !! k = Some (Some o) → is_Some o by intros o; apply (Hk o).
      rewrite (_ : (n + S k = S n + k)%nat); [|lia]. simpl.
      destruct oe as [[fv|]|]; simpl.
      + case_decide; [by apply IH|]. rewrite IH //.
        destruct (ucell_go (S n) ovs); simpl; [|done]. rewrite filter_cons_True //. simpl. lia.
      + done.
      + by apply IH.
  Qed.

  Lemma fields_disjoint_omap_filter {B} (P: B → Prop) `{!∀ x, Decision (P x)}
      (g: B → option (nat * mty)) (l: list B) :
    fields_disjoint (omap g l) → fields_disjoint (omap g (filter P l)).
  Proof.
    have Hsub : ∀ (l': list B) f, f ∈ omap g (filter P l') → f ∈ omap g l'.
    { intros l' f (x & (_ & Hx)%elem_of_list_filter & Hg)%elem_of_list_omap.
      apply elem_of_list_omap. by exists x. }
    have Hcons : ∀ x (l': list B), omap g (x :: l') =
      match g x with Some f => f :: omap g l' | None => omap g l' end by done.
    induction l as [|x l IH]; [done|]. intros Hd. rewrite filter_cons. rewrite Hcons in Hd.
    destruct (decide (P x)); [rewrite Hcons|]; destruct (g x) as [f|];
      try (apply fields_disjoint_cons in Hd as [Hf Hd]); try by apply IH.
    apply fields_disjoint_cons. split; [|by apply IH].
    apply Forall_forall=> f' Hf'. rewrite Forall_forall in Hf. by apply Hf, Hsub.
  Qed.

  Lemma NoDup_fst_filter (P: nat * FValue → Prop) `{!∀ x, Decision (P x)} (l: list (nat * FValue)) :
    NoDup l.*1 → NoDup (filter P l).*1.
  Proof.
    induction l as [|x l IH]; [done|]. rewrite fmap_cons NoDup_cons. intros [Hx Hl].
    rewrite filter_cons. case_decide; [|by apply IH].
    rewrite fmap_cons NoDup_cons. split; [|by apply IH].
    intros (e & He & (_ & Hel)%elem_of_list_filter)%elem_of_list_fmap. apply Hx.
    apply elem_of_list_fmap. by exists e.
  Qed.

  Lemma fchunks_keep_plain chs (B B': list fbyte) :
    (∀ q b, B !! q = Some (inr b) → B' !! q = Some (inr b)) →
    ∀ k p b, fchunks chs B !! k ≫= (.!! p) = Some (inr b) →
      fchunks chs B' !! k ≫= (.!! p) = Some (inr b).
  Proof.
    intros H k p b. rewrite /fchunks !list_lookup_fmap. destruct (chs !! k) as [ch|]; simpl; [|done].
    rewrite !lookup_list_slice. case_decide; [apply H|done].
  Qed.

  (** The fancy value of a represented union value with the cell entry [j] dropped, at the
      bytes with field [j] replaced by plain bytes [bs]: the other cell entries stay (they are
      apart from field [j], [union_fok]). *)
  Lemma union_fval_forget R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) ces fbs (j: fin (length 𝔄l)) fvy bs :
    syn_fval x = Some (FVUnion x.1 ces) →
    frepr R (syn_mty (unionₛ UL 𝔄l)) fbs (FVUnion x.1 ces) →
    (fin_to_nat j, fvy) ∈ ces → length bs = syn_bsize (𝔄l !!ₗ j) →
    syn_fval (𝔄:=unionₛ UL 𝔄l)
      (union_fchunks UL 𝔄l (list_inserts (union_offset UL 𝔄l j) (inr <$> bs) fbs), pset x.2 j None) =
      Some (FVUnion (union_fchunks UL 𝔄l (list_inserts (union_offset UL 𝔄l j) (inr <$> bs) fbs))
        (filter (λ e: nat * FValue, e.1 ≠ fin_to_nat j) ces)) ∧
    frepr R (syn_mty (unionₛ UL 𝔄l)) (list_inserts (union_offset UL 𝔄l j) (inr <$> bs) fbs)
      (FVUnion (union_fchunks UL 𝔄l (list_inserts (union_offset UL 𝔄l j) (inr <$> bs) fbs))
        (filter (λ e: nat * FValue, e.1 ≠ fin_to_nat j) ces)).
  Proof.
    intros Hx Hr Hin Hlbs.
    remember (list_inserts (union_offset UL 𝔄l j) (inr <$> bs) fbs) as fbs' eqn:Efbs'.
    remember (filter (λ e: nat * FValue, e.1 ≠ fin_to_nat j) ces) as ces' eqn:Eces'.
    have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l).
    destruct HL as (HlenL & Hwf & Hcov).
    have Hwf' := Hwf. apply mty_wf_union_inv in Hwf' as ((Hbd & _ & Hchb) & _ & _).
    destruct (union_frepr_chunks _ _ _ _ _ _ Hx Hr) as (Hx1 & Hlen & _).
    have Hb := union_offset_bound UL 𝔄l j.
    have Hn : syn_bsize (𝔄l !!ₗ j) = mty_size (syn_mty (𝔄l !!ₗ j)) by done.
    have Hlen' : length fbs' = length fbs by rewrite Efbs' length_inserts.
    have Hfj := union_fields_lookup UL 𝔄l j.
    have Hout : ∀ p, ¬ (union_offset UL 𝔄l j ≤ p < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
        fbs' !! p = fbs !! p.
    { intros p Hp. rewrite Efbs'. apply list_lookup_inserts_out. rewrite length_fmap Hlbs. lia. }
    have Hinj : ∀ p fb, (union_offset UL 𝔄l j ≤ p < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat →
        fbs' !! p = Some fb → is_plain fb.
    { intros p fb Hp. rewrite Efbs' list_lookup_inserts; [|rewrite length_fmap; lia|].
      - intros (b & _ & ->)%list_lookup_fmap_Some. by eexists.
      - rewrite Hlen. rewrite /union_size in Hb |- *. lia. }
    destruct x as [cs os]. cbn [fst snd] in *. subst cs.
    have Hx0 := Hx. rewrite syn_fval_union in Hx0. cbn [fst snd] in Hx0.
    apply union_fval_spec in Hx0 as (ces0 & Hces0 & Hces & Hok). injection Hces0 as <-.
    have Hlovs := length_uentries ((union_fchunks UL 𝔄l fbs, os) : ~~(unionₛ UL 𝔄l)).
    set ovs := union.uentries ((union_fchunks UL 𝔄l fbs, os) : ~~(unionₛ UL 𝔄l)) in Hces Hok Hlovs.
    have Hr0 := Hr. rewrite syn_mty_union in Hr0.
    destruct (frepr_union_inv _ _ _ _ _ _ _ _ Hr0)
      as (_ & _ & ufs & Hnd & Hufs & Hdisj & Hce & Hfs & Hpad).
    destruct (ucell_entries_spec _ _ Hces) as (H1 & H2 & H3 & H4).
    destruct (union_fok_spec _ _ _ _ _ Hok) as (_ & HentX & _ & _ & _).
    rewrite (omap_Forall2 _ _ _ Hufs) in HentX.
    have Hufs_eq := omap_Forall2 _ _ _ Hufs.
    apply elem_of_list_lookup in Hin as [kj Hkj].
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hkj) as (fj & Hufj & Hfj').
    cbn [fst] in Hfj'. rewrite Hfj in Hfj'. injection Hfj' as <-.
    (* The fields of the other cell entries and of the cell-free entries are apart from
       field [j]. *)
    have Hapc : ∀ k e f, ces !! k = Some e → ufs !! k = Some f → e.1 ≠ fin_to_nat j →
        (f.1 + mty_size f.2 ≤ union_offset UL 𝔄l j ∨
         union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ f.1)%nat.
    { intros k e [o2 m2] Hk Hf Hne.
      have Hkk : k ≠ kj. { intros ->. rewrite Hkj in Hk. injection Hk as <-. by apply Hne. }
      have := Hdisj k kj o2 m2 _ _ Hkk Hf Hufj. simpl. lia. }
    have Hapf : ∀ k f fv, zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! k = Some f →
        ovs !! k = Some (Some (Some fv)) → fv_cells fv = [] →
        (f.1 + mty_size f.2 ≤ union_offset UL 𝔄l j ∨
         union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j) ≤ f.1)%nat.
    { intros k f fv Hf Hov Hc. destruct (HentX k f fv Hf Hov Hc) as (_ & _ & _ & Hap).
      have Hm := Forall_lookup_1 _ _ _ _ Hap Hufj. simpl in Hm. lia. }
    have Hces'_in : ∀ e, e ∈ ces' ↔ e ∈ ces ∧ e.1 ≠ fin_to_nat j.
    { intros e. rewrite Eces' elem_of_list_filter. naive_solver. }
    set ufs' := omap (λ e: nat * FValue,
      zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! e.1) ces'.
    have Hufs' : Forall2 (λ e f,
        zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f) ces' ufs'.
    { apply omap_Forall2_is_Some. intros e (He & _)%Hces'_in.
      apply elem_of_list_lookup in He as [k Hk]. destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hk) as (f & _ & Hf).
      rewrite Hf. by eexists. }
    have Hufs'_in : ∀ f, f ∈ ufs' ↔ ∃ e, (e ∈ ces ∧ e.1 ≠ fin_to_nat j) ∧
        zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f.
    { intros f. rewrite /ufs' elem_of_list_omap. setoid_rewrite Hces'_in. done. }
    have Hufs_in : ∀ f, f ∈ ufs → ∃ e, e ∈ ces ∧
        zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f.
    { intros f. rewrite -Hufs_eq elem_of_list_omap. done. }
    have Hsub : ∀ f, f ∈ ufs' → f ∈ ufs.
    { intros f (e & [He _] & Hef)%Hufs'_in. rewrite -Hufs_eq elem_of_list_omap. by exists e. }
    have Hdisj' : fields_disjoint ufs'.
    { rewrite /ufs' Eces'. apply fields_disjoint_omap_filter. by rewrite Hufs_eq. }
    (* The fields of the other cell entries, at the new bytes. *)
    have Hpl' : ∀ p fb, fbs' !! p = Some fb → ¬ in_field ufs' p → is_plain fb.
    { intros p fb Hp Hnin.
      destruct (decide (union_offset UL 𝔄l j ≤ p < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat)
        as [Hr'|Hr']; [by apply (Hinj p)|].
      rewrite Hout // in Hp. apply (Hpad p fb Hp). intros (f & Hf & Hpf). apply Hnin.
      destruct (Hufs_in f Hf) as (e & He & Hef). exists f. split; [|done]. apply Hufs'_in.
      exists e. split; [|done]. split; [done|]. intros Hej. apply Hr'.
      rewrite Hej Hfj in Hef. injection Hef as <-. simpl in Hpf. lia. }
    have Hovs' : union.uentries ((union_fchunks UL 𝔄l fbs', pset os j None) : ~~(unionₛ UL 𝔄l)) =
        <[fin_to_nat j:=None]> ovs.
    { rewrite /ovs /union.uentries. cbn [snd].
      apply (plist_to_list_pmap_pset (λ X (o0: option (~~X)),
        match o0 with Some y => Some (syn_fval y) | None => None end)). }
    have Hces' : ucell_entries (<[fin_to_nat j:=None]> ovs) = Some ces'.
    { rewrite /ucell_entries ucell_go_insert_none_filter; [|intros o0 Ho; by apply (H3 _ _ Ho)].
      rewrite -/(ucell_entries ovs) Hces /= Eces'. done. }
    have Hok' : union_fok UL (syn_mty <$> 𝔄l) (union_fchunks UL 𝔄l fbs') (<[fin_to_nat j:=None]> ovs) ces'.
    { rewrite /union_fok. cbv zeta. rewrite !andb_True. split_and!.
      - apply bool_decide_pack. rewrite /union_fchunks /union_chs /fchunks.
        apply Forall2_fmap_l, Forall_Forall2_diag, Forall_lookup. intros k [o2 n2] Hk.
        have := Forall_lookup_1 _ _ _ _ Hchb Hk. simpl.
        rewrite /list_slice length_take length_drop Hlen' Hlen /union_size. lia.
      - apply forallb_True, Forall_lookup=> k [f oe] Hk.
        apply lookup_zip_with_Some in Hk as (f' & oe' & [= <- <-] & Hf & Hoe). cbn [fst snd].
        destruct (decide (k = fin_to_nat j)) as [->|Hkj'].
        { rewrite list_lookup_insert in Hoe; [|rewrite Hlovs; apply fin_to_nat_lt].
          by injection Hoe as <-. }
        rewrite list_lookup_insert_ne in Hoe; [|done].
        destruct oe as [[fv|]|]; [|by destruct (H3 _ _ Hoe)|done].
        rewrite /uentry_okb. destruct (decide (fv_cells fv = [])) as [Hc|Hc]; last first.
        { apply orb_True; left. by apply bool_decide_pack. }
        apply orb_True; right.
        destruct (HentX _ _ _ Hf Hoe Hc) as (v & -> & Hdec & Hap).
        rewrite fv_unlift_lift /ufield_okb. apply andb_True. split.
        + apply bool_decide_pack. rewrite -Hdec.
          rewrite /union_fchunks /union_chs.
          rewrite -(union_fchunks_decode UL 𝔄l fbs' k f) ?Hlen' //.
          rewrite -(union_fchunks_decode UL 𝔄l fbs k f) //.
          rewrite /list_slice -!fmap_drop -!fmap_take -/(list_slice _ _ fbs') -/(list_slice _ _ fbs).
          rewrite Efbs' list_slice_inserts_out //. rewrite length_fmap Hlbs.
          by apply (Hapf k f (fv_lift v)).
        + apply bool_decide_pack. rewrite /fields_apart Forall_forall. intros f2 Hf2.
          rewrite /fields_apart Forall_forall in Hap. by apply Hap, Hsub.
      - apply Is_true_true_2, ulabels_okb_intro. intros kk c ch p g Hc Hch Hp.
        rewrite /union_fchunks /union_chs /fchunks list_lookup_fmap Hch in Hc. injection Hc as <-.
        rewrite lookup_list_slice in Hp. case_decide as Hpl; [|done].
        have Hnj : ¬ (union_offset UL 𝔄l j ≤ ch.1 + p < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat.
        { intros Hr'. destruct (Hinj _ _ Hr' Hp) as [? [=]]. }
        rewrite Hout // in Hp.
        destruct (decide (in_field ufs (ch.1 + p))) as [(f & Hf & Hpf)|Hnin]; last first.
        { destruct (Hpad _ _ Hp Hnin) as [? [=]]. }
        destruct (Hufs_in f Hf) as (e & He & Hef).
        exists f. split; [|done]. apply Hufs'_in. exists e. split; [|done]. split; [done|].
        intros Hej. apply Hnj. rewrite Hej Hfj in Hef. injection Hef as <-. simpl in Hpf. lia.
      - by apply bool_decide_pack. }
    split.
    - rewrite syn_fval_union. cbn [fst]. rewrite Hovs' /union_fval Hces' /=.
      by rewrite (Is_true_true_1 _ Hok').
    - rewrite syn_mty_union. apply (frepr_union _ _ _ _ _ _ _ ufs').
      + by rewrite Hlen' Hlen.
      + rewrite Eces'. by apply NoDup_fst_filter.
      + done.
      + done.
      + intros k e f Hk Hf.
        have He : e ∈ ces' by eapply elem_of_list_lookup_2.
        apply Hces'_in in He as [He Hej]. apply elem_of_list_lookup in He as [k0 Hk0].
        destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hk0) as (f0 & Hf0 & Hef0).
        have Hef := Forall2_lookup_lr _ _ _ _ _ _ Hufs' Hk Hf. rewrite Hef0 in Hef. injection Hef as <-.
        exact (Hce k0 e f0 Hk0 Hf0).
      + intros k e f Hk Hf.
        have He : e ∈ ces' by eapply elem_of_list_lookup_2.
        apply Hces'_in in He as [He Hej]. apply elem_of_list_lookup in He as [k0 Hk0].
        destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hk0) as (f0 & Hf0 & Hef0).
        have Hef := Forall2_lookup_lr _ _ _ _ _ _ Hufs' Hk Hf. rewrite Hef0 in Hef. injection Hef as <-.
        rewrite Efbs' list_slice_inserts_out; [exact (Hfs k0 e f0 Hk0 Hf0)|].
        rewrite length_fmap Hlbs. exact (Hapc k0 e f0 Hk0 Hf0 Hej).
      + done.
  Qed.

  (** Forgetting the cells of contents at the fancy bytes [fbs]: plain bytes that keep the
      plain bytes of [fbs] ([fb_agree]). *)
  Lemma gcells_forget_agree E l m fv R fbs :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m → reg_wf R → frepr R m fbs fv →
    gcells_ctx -∗ £ 1 -∗ gfbytes l fbs -∗ gcells l m fv ={E}=∗
      ∃ bs, l ↦b bs ∗ ⌜length bs = length fbs ∧ fb_agree fbs bs⌝.
  Proof.
    iIntros (HE Hwf HR Hrep) "#GC Lc Hfb C".
    iApply (gcells_open_with _ (gfbytes l fbs ∗ gcells l m fv)%I with "GC Lc [] [$Hfb $C]");
      [done|].
    iIntros (Reg) "[#Ctx Auth] [Hfb C]".
    iMod (gopen_rec Reg (size Reg) R m fbs fv HR Hrep [] l Hwf with "Ctx Auth [] Hfb C")
      as (bs v) "(Auth & _ & Hbs & %Hd & %Hag & _)".
    { constructor. } { by intros ? ?%elem_of_nil. } { simpl. lia. } { by rewrite /gtoks. }
    iModIntro. iFrame "Ctx Auth". iExists bs. iFrame. iPureIntro. split; [|done].
    rewrite (decode_value_length _ _ _ Hd) (frepr_length _ _ _ _ HR Hrep). done.
  Qed.

  (** The bytes [fb] of field [j] of a union [y] after the cells of the field are forgotten:
      bytes of the size of the field; if entry [j] is valid, plain bytes that keep the plain
      bytes of the chunks of [y]; otherwise bytes that leave the chunks unchanged. *)
  Definition ufield_forget {UL 𝔄l} (j: fin (length 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) (fb: list fbyte)
      : Prop :=
    length fb = syn_bsize (𝔄l !!ₗ j) ∧
    match y.2 -!! j with
    | Some _ => (∃ bs, fb = inr <$> bs) ∧ ∀ k p b, y.1 !! k ≫= (.!! p) = Some (inr b) →
        union_merge UL 𝔄l y.1 j fb !! k ≫= (.!! p) = Some (inr b)
    | None => union_merge UL 𝔄l y.1 j fb = y.1
    end.

  (** Forgetting the cells of field [j] of the frozen bytes of a union: entry [j] becomes
      [None] and the bytes of the field become [fb] ([ufield_forget]); the cells of a valid
      entry [j] are moved out and leaked, those of the other entries are kept (they are apart
      from field [j]). This needs the registry and a credit. *)
  Lemma bytes_frz_union_forget_field {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) (j: fin (length 𝔄l)) x l
      B E :
    lazyE ∪ ↑gcellsN ⊆ E →
    gcells_ctx -∗ £ 1 -∗ bytes_frz T l x B ={E}=∗ ∃ fb, ⌜ufield_forget j x fb⌝ ∗
      bytes_frz T l (union_merge UL 𝔄l x.1 j fb, pset x.2 j None)
        (list_inserts (union_offset UL 𝔄l j) fb B).
  Proof.
    iIntros (HE) "#GC £ Fz". iDestruct (bytes_frz_union_chunks with "Fz") as %Hc.
    iDestruct (bytes_frz_length with "Fz") as %HlB. rewrite syn_bsize_union in HlB.
    destruct x as [rc os]. cbn [fst snd] in Hc |- *.
    have Hb := union_offset_bound UL 𝔄l j.
    have Hmerge : ∀ fb, length fb = syn_bsize (𝔄l !!ₗ j) →
        union_merge UL 𝔄l rc j fb = union_fchunks UL 𝔄l (list_inserts (union_offset UL 𝔄l j) fb B).
    { intros fb Hl.
      have HB : B = take (union_offset UL 𝔄l j) B ++
          list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B ++
          drop (union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j)) B.
      { by rewrite /list_slice -drop_drop !take_drop. }
      rewrite Hc (list_inserts_split B fb); [|lia]. rewrite Hl {1}HB.
      apply union_merge_fchunks; [rewrite length_take; lia|].
      rewrite Hl /list_slice length_take length_drop. lia. }
    have Hslen : length (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B) =
        syn_bsize (𝔄l !!ₗ j).
    { rewrite /list_slice length_take length_drop. lia. }
    have Hins : list_inserts (union_offset UL 𝔄l j)
        (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B) B = B.
    { apply list_eq=> p.
      destruct (decide (union_offset UL 𝔄l j ≤ p < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat)
        as [Hp|Hp].
      - rewrite list_lookup_inserts; [|rewrite Hslen; lia|lia].
        rewrite lookup_list_slice decide_True; [|lia]. f_equal. lia.
      - apply list_lookup_inserts_out. rewrite Hslen. lia. }
    destruct (os -!! j) as [y|] eqn:Hy; last first.
    { (* An invalid entry: nothing changes. *)
      iModIntro. iExists (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B). iSplit.
      - iPureIntro. rewrite /ufield_forget /= Hy. split; [exact Hslen|].
        rewrite Hmerge // Hins. done.
      - rewrite Hmerge // Hins -Hc -Hy pset_lookup_id. done. }
    iDestruct "Fz" as "[%Hal (%R & %fv & Hfb & ((%Hlen & %fv1 & %Hfv1 & %Hrep) & %HR & %Hfv) & C)]".
    rewrite Hfv in Hfv1. injection Hfv1 as <-.
    have Hfv' := Hfv. rewrite -ty_fval_eq in Hfv'. have Hrep' := Hrep. rewrite -ty_mty_eq in Hrep'.
    destruct (union_frepr_field _ _ _ _ _ _ _ _ Hfv' Hrep' Hy)
      as (fvy & Hfy & Hry & ces & -> & Hor). cbn [fst] in *.
    destruct (decide (fv_cells fvy = [])) as [Hnc|Hnc].
    { (* No cells in entry [j]: the bytes do not change. *)
      destruct (plain_inr (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B)) as [bs Hbs].
      { apply (frepr_plain_of_nocells _ _ _ _ Hry Hnc). }
      iModIntro. iExists (list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) B). iSplit.
      - iPureIntro. rewrite /ufield_forget /= Hy. split; [exact Hslen|]. split; [by exists bs|].
        rewrite Hmerge // Hins -Hc. done.
      - rewrite Hmerge // Hins -Hc.
        rewrite (bytes_frz_fval_eq T l (rc, pset os j None) (rc, os)); last first.
        { rewrite -!ty_fval_eq. apply syn_fval_union_pset_none_val; [|by eexists].
          intros y' fv' Hy' Hfy'. rewrite Hy in Hy'. injection Hy' as <-.
          rewrite Hfy in Hfy'. by injection Hfy' as <-. }
        iSplit; [done|]. iExists R, _. iFrame "Hfb C". iPureIntro.
        split_and!; [|done|done]. split; [done|]. by eexists. }
    destruct Hor as [?|Hin]; [done|].
    (* The cells of entry [j] are moved out. *)
    have Hfl := union_fields_lookup UL 𝔄l j.
    iEval (rewrite -ty_mty_eq syn_mty_union gcells_union) in "C".
    iEval (rewrite -(big_opL_permutation _ _ _
      (filter_app_complement (λ e: nat * FValue, e.1 ≠ fin_to_nat j) ces)) big_sepL_app) in "C".
    iDestruct "C" as "[Crest Cj]".
    iDestruct (big_sepL_elem_of _ _ (fin_to_nat j, fvy) with "Cj") as "Cj".
    { apply elem_of_list_filter. split; [simpl; intros Hne; by apply Hne|exact Hin]. }
    iEval (cbn [fst snd]; rewrite Hfl) in "Cj".
    iEval (rewrite (gfbytes_slice l B (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j))); [|lia]) in "Hfb".
    iDestruct "Hfb" as "(F1 & Fj & F2)".
    iMod (gcells_forget_agree with "GC £ Fj Cj") as (bs) "[Hbs [%Hlbs %Hag]]";
      [done|apply syn_mty_wf|done|exact Hry|].
    rewrite Hslen in Hlbs.
    destruct (union_fval_forget R UL 𝔄l (rc, os) ces B j fvy bs Hfv' Hrep' Hin Hlbs)
      as [Hfv2 Hrep2].
    cbn [fst snd] in Hfv2. cbn [fst snd] in Hrep2.
    iModIntro. iExists (inr <$> bs). iSplit.
    { iPureIntro. rewrite /ufield_forget /= Hy. split; [by rewrite length_fmap|].
      split; [by exists bs|].
      rewrite Hmerge ?length_fmap // Hc. apply fchunks_keep_plain=> q b Hq.
      destruct (decide (union_offset UL 𝔄l j ≤ q < union_offset UL 𝔄l j + syn_bsize (𝔄l !!ₗ j))%nat)
        as [Hr|Hr].
      - rewrite list_lookup_inserts; [|rewrite length_fmap; lia|lia].
        rewrite list_lookup_fmap (Hag (q - union_offset UL 𝔄l j)%nat b); [done|].
        rewrite lookup_list_slice decide_True; [|lia].
        by rewrite (_ : (union_offset UL 𝔄l j + (q - union_offset UL 𝔄l j) = q)%nat); [|lia].
      - rewrite list_lookup_inserts_out //. rewrite length_fmap Hlbs. lia. }
    rewrite Hmerge ?length_fmap //.
    iSplit; [done|]. iExists R, _.
    iSplitL "F1 Hbs F2".
    { rewrite (gfbytes_slice l (list_inserts _ _ B) (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)));
        [|rewrite length_inserts; lia].
      rewrite (list_inserts_split B (inr <$> bs)); [|rewrite length_fmap; lia].
      rewrite length_fmap Hlbs.
      rewrite take_app_length'; [|rewrite length_take; lia].
      rewrite /list_slice drop_app_length'; [|rewrite length_take; lia].
      rewrite take_app_length'; [|by rewrite length_fmap].
      rewrite (app_assoc (take _ B)) drop_app_length';
        [|rewrite length_app length_take length_fmap; lia].
      rewrite gfbytes_bytes. iFrame. }
    iSplit.
    { iPureIntro. split_and!; [|done|by rewrite -ty_fval_eq].
      split; [rewrite length_inserts ty_bsize_eq syn_bsize_union; lia|].
      eexists. split; [by rewrite -ty_fval_eq|by rewrite -ty_mty_eq]. }
    rewrite -ty_mty_eq syn_mty_union gcells_union. iFrame "Crest".
  Qed.

  Lemma bytes_frz_union_drop {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) j (y: ~~(unionₛ UL 𝔄l)) l fbs :
    syn_nocell (𝔄l !!ₗ j) → bytes_frz T l y fbs ⊢ bytes_frz T l (y.1, pset y.2 j None) fbs.
  Proof.
    iIntros (Hn) "B". iDestruct (bytes_frz_fval with "B") as %[fv Hfv].
    rewrite -ty_fval_eq in Hfv. rewrite (bytes_frz_fval_eq T l y (y.1, pset y.2 j None)); [done|].
    rewrite -!ty_fval_eq. destruct y as [cs xs]. symmetry.
    apply syn_fval_union_pset_none; [done|by eexists].
  Qed.

  Lemma union_ty_own_laterN_drop_at {𝔄l} UL (tyl: typel 𝔄l) m j cs' (y: ~~(unionₛ UL 𝔄l)) d g tid :
    ▷^m (union_ty UL tyl).(ty_gho_own) y d g tid ⊢
    ▷^m (union_ty UL tyl).(ty_gho_own) (cs', pset y.2 j None) d g tid.
  Proof.
    destruct y as [cs xs]. iIntros "G". iDestruct (union_ty_own_laterN_split with "G") as "G".
    iApply union_ty_own_laterN_all. iApply (big_sepL_mono with "G"). iIntros (k j' _) "H".
    cbn [snd]. destruct (decide (j' = j)) as [->|Hne].
    - rewrite (pset_lookup (F:=λ 𝔅, option (~~𝔅))) /oprop. by iApply bi.laterN_intro.
    - by rewrite (pset_lookup_ne (F:=λ 𝔅, option (~~𝔅))).
  Qed.

  Lemma union_ty_own_laterN_drop {𝔄l} UL (tyl: typel 𝔄l) m j (y: ~~(unionₛ UL 𝔄l)) d g tid :
    ▷^m (union_ty UL tyl).(ty_gho_own) y d g tid ⊢
    ▷^m (union_ty UL tyl).(ty_gho_own) (y.1, pset y.2 j None) d g tid.
  Proof. apply union_ty_own_laterN_drop_at. Qed.

  (** The leaf of a union with the cell-free entry [j] dropped (at any backend). *)
  Lemma union_leaf_drop_b bk m {UL 𝔄l} (tyl: typel 𝔄l) j (y: ~~(unionₛ UL 𝔄l)) tπ d g tid l :
    syn_nocell (𝔄l !!ₗ j) →
    bleaf (leaf_bownb bk false m (union_ty UL tyl) PatLeaf) (inl (PlaceIn y)) tπ d g tid l ⊢
    bleaf (leaf_bownb bk false m (union_ty UL tyl) PatLeaf)
      (inl (PlaceIn ((y.1, pset y.2 j None) : ~~(unionₛ UL 𝔄l)))) tπ d g tid l.
  Proof.
    iIntros (Hn) "(%bπ & %Ht & %y' & %fbs & -> & %Hb & B & Gho)".
    iExists bπ. iSplit; [done|]. iExists (y.1, pset y.2 j None), fbs. iSplit; [done|].
    iSplit; [done|]. rewrite /ofty_owned_atb !bkfrz_b !bytes_frz_b_g. iDestruct "B" as "[$ B]".
    iSplitL "B".
    - iDestruct (bytes_frz_g_fval with "B") as %[fv Hfv]. rewrite -ty_fval_eq in Hfv.
      rewrite (bytes_frz_g_fval_eq _ l y (y.1, pset y.2 j None)); [done|].
      destruct y as [cs xs]. symmetry. apply syn_fval_union_pset_none; [done|by eexists].
    - by iApply union_ty_own_laterN_drop.
  Qed.

  Lemma upat_p_pset_none {F: syn_type → Type} {𝔄l} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔄l) j :
    upat_p (pset rs j None) = <[fin_to_nat j:=false]> (upat_p rs).
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH] in rs, j |- *; [inv_fin j|]. destruct rs as [o rs].
    inv_fin j; [done|]. intros j. by rewrite /= IH.
  Qed.

  Lemma hcmap_usel_insert_false {𝔄l} (tyl: typel 𝔄l) vm (j: fin (length 𝔄l)) :
    hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl (<[fin_to_nat j:=false]> vm)) =
      <[fin_to_nat j:=false]> (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)).
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in vm, j |- *; [inv_fin j|]. inv_fin j.
    - by destruct vm.
    - intros j. destruct vm as [|b vm].
      + have H := IH [] j. change (<[fin_to_nat j:=false]> ([]: list bool)) with ([]: list bool) in H.
        simpl. f_equal. by rewrite H list_insert_insert.
      + cbn [usel hcmap head tail default]. by rewrite IH.
  Qed.

  Lemma uapart_insert_false UL 𝔄l (vm: list bool) (j: fin (length 𝔄l)) :
    uapart UL 𝔄l vm → uapart UL 𝔄l (<[fin_to_nat j:=false]> vm).
  Proof.
    apply uapart_mono=> k. destruct (decide (fin_to_nat k = fin_to_nat j)) as [->|Hne].
    - destruct (decide (fin_to_nat j < length vm)%nat).
      + by rewrite list_lookup_insert.
      + rewrite list_insert_ge; [done|lia].
    - by rewrite list_lookup_insert_ne.
  Qed.
  Lemma usel_hlookup_Some {𝔄l} (tyl: typel 𝔄l) vm (j: fin (length 𝔄l)) :
    is_Some (usel tyl vm +!! j) → vm !! fin_to_nat j = Some true.
  Proof.
    induction tyl as [|𝔄 𝔄l ty0 tyl IH] in vm, j |- *; [inv_fin j|]. inv_fin j.
    - destruct vm as [|[] vm]; simpl; intros [? Hs]; done.
    - intros j. destruct vm as [|b vm]; simpl; intros H; [by apply (IH [] j) in H|by apply (IH vm j)].
  Qed.

  (** The fields valid in [vm] are valid entries of the value (the others may be valid or
      not). *)
  Lemma lty_vin_union_leaves {UL 𝔄l} (tyl: typel 𝔄l) vm (y: ~~(unionₛ UL 𝔄l)) :
    (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true → is_Some (y.2 -!! j)) →
    lty_vin (UnionLty UL tyl (uleaves tyl vm)) y.
  Proof.
    intros Hvm. apply lty_vin_union. intros j lt. rewrite /uleaves uofty_hlookup.
    destruct (usel tyl vm +!! j) as [ty|] eqn:Hj; [|done]. intros [= <-].
    destruct (Hvm j) as [z Hz]; [apply (usel_hlookup_Some tyl); by rewrite Hj|]. by exists z.
  Qed.

End union_leaves.

(** * Unfold (U) and fold (F) *)

Section union_rules.
  Context `{!typeG Σ}.

  (** In [Uniq] mode: the body of the borrow of a union leaf whose valid entries are the fields
      valid in [vm] is switched to the node of the union of the leaves of [vm] (same
      denotation). *)
  Lemma union_leaves_unfold_uniq {UL 𝔄l} (tyl: typel 𝔄l) vm κ ξi (y: ~~(unionₛ UL 𝔄l)) ζm q
      d g tid l E G :
    upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) →
    uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)) → Timeless G →
    ↑Nllft ∪ ↑prophN ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    ltype_own (Uniq κ ξi) (OfTy (union_ty UL tyl)) (inl (PlaceIn y)) d g tid l ={E}=∗
    ltype_own (Uniq κ ξi) (UnionLty UL tyl (uleaves tyl vm))
      (lty_rfn (UnionLty UL tyl (uleaves tyl vm)) y ζm q) d g tid l ∗ G.
  Proof.
    iIntros (Hp Hap ? HE) "#LFT #PROPH #UNIQ #Gk G H".
    have Hr := lty_rfn_union_uofty tyl (usel tyl vm) y ζm q Hp.
    iApply (cpd_unfold_uniq_gen (UnionLty UL tyl (uleaves tyl vm)) κ _ y
      (λ x' fbs, x' = y ∧ y.1 = union_fchunks UL 𝔄l fbs ∧ length fbs = syn_bsize (unionₛ UL 𝔄l))
      (λ _ fbs, bt_leaf fbs) with "LFT PROPH UNIQ Gk G [H]").
    - done.
    - done.
    - apply pat_blk_union_uofty.
    - rewrite /uleaves Hr. by eexists.
    - rewrite /uleaves Hr. apply prfn_rsv_uin.
    - intros t π. rewrite /uleaves Hr. apply prfn_bpins_t_uin.
    - by apply prfn_pmeta_syn_sized.
    - by rewrite syn_pmeta_sized.
    - intros x' fbs (-> & Hc & Hl). split_and!; [|done|done].
      intros π. rewrite /uleaves Hr prfn_den_union_uin. by rewrite -surjective_pairing.
    - intros d' g' fbs. rewrite lty_fold_union_leaves /uniq_payload_at vbytes_frz_sized.
      iIntros "[B Upd]". iDestruct (bytes_frz_length with "B") as %Hl.
      iDestruct (bytes_frz_union_chunks with "B") as %Hc.
      iExists y. iSplit; [done|]. rewrite /uniq_payload_at vbytes_frz_sized. iFrame.
    - intros x' d' g' fbs (-> & _ & _). rewrite lty_fold_union_leaves vbytes_frz_sized.
      iIntros "[Gho B]".
      iMod (union_uofty_unfold_b _ [] true true false 0 tyl (usel tyl vm) y ζm q (λ _, bt_leaf fbs)
        with "[] [Gho B]") as "N"; [apply bkN_lazyE|done|done|done| |].
      { rewrite uftys_usel. iApply union_leaf_intro. iFrame. }
      iModIntro. iExists (λ _, bt_leaf fbs). iSplit; [iPureIntro; apply bt_agree_refl|]. iExact "N".
    - done.
    - by rewrite lty_fold_union_leaves.
  Qed.

  (** In [Uniq] mode: the body of the borrow of a union of leaves is switched to the leaf of
      its folded type, at a value given by a conversion of the leaf. *)
  Lemma union_uofty_fold_uniq_gen {UL 𝔄l} (tyl: typel 𝔄l) os κ ξi (Q: ~~(unionₛ UL 𝔄l) → Prop)
      (y: ~~(unionₛ UL 𝔄l)) ζm q d g tid l E G :
    (upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os →
      uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os) → ∀ d g fbs,
      ty_gho_own (union_ty UL (uftys tyl os)) y d g tid ∗
        bytes_frz (union_ty UL (uftys tyl os)) l y fbs ⊢
      ∃ x, ⌜Q x⌝ ∗ ty_gho_own (union_ty UL (uftys tyl os)) x d g tid ∗
        bytes_frz (union_ty UL (uftys tyl os)) l x fbs) →
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    (G &&{↑NllftG}&&> @[ty_lft (union_ty UL (uftys tyl os))]) -∗ G -∗ £1 -∗
    ltype_own (Uniq κ ξi) (UnionLty UL tyl (uofty os))
      (lty_rfn (UnionLty UL tyl (uofty os)) y ζm q) d g tid l ={E}=∗
    ∃ x, ⌜Q x⌝ ∗ ltype_own (Uniq κ ξi) (OfTy (union_ty UL (uftys tyl os))) (inl (PlaceIn x))
      d g tid l ∗ G.
  Proof.
    iIntros (Hconv ??) "#LFT #PROPH #UNIQ #Gk #Gty G £ H".
    iMod (cpd_fold_uniq_gen (UnionLty UL tyl (uofty os)) κ ξi Q
      with "LFT PROPH UNIQ Gk [] G £ H") as (x Hx) "[H G]"; [done| |done| |].
    - iIntros (x₀ bπ d' g' _) "N". rewrite lty_fold_union_uofty. setoid_rewrite vbytes_frz_sized.
      iMod (union_uofty_fold_b with "[] N") as (fbs0 (Hp & Hap & _)) "N"; [apply bkN_lazyE|done|].
      iDestruct (union_leaf_elim with "N") as (fbs _) "[Gho B]".
      iDestruct (Hconv Hp Hap with "[$Gho $B]") as (x Hx) "[Gho B]". iModIntro. iExists x, fbs.
      iFrame. iPureIntro. split; [done|]. by rewrite (prfn_pmeta_syn_sized _ x).
    - by rewrite lty_fold_union_uofty.
    - iModIntro. iExists x. rewrite lty_fold_union_uofty. by iFrame.
  Qed.

  (** The unfold (U) at the hole of [K], at its byte tree in [Owned] mode (the same tree), at
      the backend [bkh] of the hole. *)
  Lemma hole_union_unfold {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) (tyl: typel 𝔄l) vm x ζm tπh
      bkh dh gh tid lh E (G: iProp Σ) :
    upat_p (pctx_get K x).2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) →
    uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)) →
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bkh -∗
    (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    hole_bown bkh false false (pctx_hinv K false) (OfTy (union_ty UL tyl)) (pctx_kind K (Owned 0) x)
      PatLeaf (inl (PlaceIn (pctx_get K x))) tπh dh gh tid lh ={E}=∗
    ⌜hole_ok K (pctx_kind K (Owned 0) x) None (inl (PlaceIn (pctx_get K x)))
      (lty_rfn (UnionLty UL tyl (uleaves tyl vm)) (pctx_get K x) ζm (pctx_vpath K)) tπh tπh⌝ ∗
    hole_bown bkh false false (pctx_hinv K false) (UnionLty UL tyl (uleaves tyl vm))
      (pctx_kind K (Owned 0) x) (lty_pat (UnionLty UL tyl (uleaves tyl vm)))
      (lty_rfn (UnionLty UL tyl (uleaves tyl vm)) (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ∗
    G.
  Proof.
    iIntros (Hp Hap ? HE) "#LFT #PROPH #UNIQ #Wf #Gk G H". set y := pctx_get K x.
    have Hr := lty_rfn_union_uofty tyl (usel tyl vm) y ζm (pctx_vpath K) Hp.
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iMod (union_uofty_unfold_b _ bkh false false (pctx_hinv K false) _ tyl (usel tyl vm) y ζm
        (pctx_vpath K) with "Wf [H]") as "H"; [etrans; [apply bkN_lazyE|done]|done|done| |].
      { rewrite uftys_usel. iEval (cbn [ltype_obownb]) in "H". iExact "H". }
      iModIntro. iFrame "G H". iPureIntro. rewrite /uleaves Hr.
      apply hole_keep_ok, hole_keep_bytes; [done| |by apply hole_rpin_same_marks].
      intros n' π. by rewrite prfn_bmask_uin prfn_bmask_inl. }
    rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok].
    iAssert (|={E}=> ltype_own_cp false false (UnionLty UL tyl (uleaves tyl vm))
      (pctx_kind K (Owned 0) x) (lty_pat (UnionLty UL tyl (uleaves tyl vm)))
      (lty_rfn (UnionLty UL tyl (uleaves tyl vm)) y ζm (pctx_vpath K)) dh gh tid lh ∗ G)%I
      with "[G H]" as ">[H G]".
    { rewrite (pctx_kind_uniq K κ) //.
      iApply (union_leaves_unfold_uniq with "LFT PROPH UNIQ [] G H"); [done|done|
        trans lazyE; [rewrite /lazyE; solve_ndisj|done]|].
      iApply (guards_transitive with "Gk"). by iApply pctx_lft_uend. }
    iModIntro. iSplit; [done|]. rewrite (pctx_kind_uniq K κ) //. iFrame.
  Qed.

  (** The fold (F) at the hole of [K], at the backend [bkh] of the hole (in [Owned] mode, a
      new tree with the bytes of the old one); the valid entries of the value are those of
      [os], and they satisfy [uapart]. *)
  Lemma hole_union_fold {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l) os x ζm tπh
      bkh dh gh tid lh E (G: iProp Σ) :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bkh -∗
    (G &&{↑NllftG}&&> @[pctx_ulft K (UnionLty UL tyl (uofty os)) ⊓ κx]) -∗ G -∗ £1 -∗
    hole_bown bkh false false (pctx_hinv K false) (UnionLty UL tyl (uofty os))
      (pctx_kind K (Owned 0) x) (lty_pat (UnionLty UL tyl (uofty os)))
      (lty_rfn (UnionLty UL tyl (uofty os)) (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
    ⌜upat_p (pctx_get K x).2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
      uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os)⌝ ∗
    ∃ tπh', ⌜hole_ok K (pctx_kind K (Owned 0) x) None
      (lty_rfn (UnionLty UL tyl (uofty os)) (pctx_get K x) ζm (pctx_vpath K))
      (inl (PlaceIn (pctx_get K x))) tπh tπh'⌝ ∗
    hole_bown bkh false false (pctx_hinv K false) (OfTy (union_ty UL (uftys tyl os)))
      (pctx_kind K (Owned 0) x) PatLeaf (inl (PlaceIn (pctx_get K x))) tπh' dh gh tid lh ∗ G.
  Proof.
    iIntros (? HE) "#LFT #PROPH #UNIQ #Wf #Gk G £ H". set y := pctx_get K x.
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iMod (union_uofty_fold_b with "Wf H") as (fbs (Hp & Hap & Ht)) "L";
        [etrans; [apply bkN_lazyE|done]|].
      have Hr := lty_rfn_union_uofty tyl os y ζm (pctx_vpath K) Hp.
      iModIntro. iSplit; [done|]. iExists (λ _, bt_leaf fbs). iFrame "G L". iPureIntro.
      apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite (proj1 (Ht π))| |apply hole_rpin_leaf].
      intros n' π. by rewrite Hr prfn_bmask_uin prfn_bmask_inl. }
    rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok].
    iAssert (|={E}=> ⌜upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
        uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os)⌝ ∗
      ltype_own_cp false false (OfTy (union_ty UL (uftys tyl os))) (pctx_kind K (Owned 0) x)
        PatLeaf (inl (PlaceIn y)) dh gh tid lh ∗ G)%I with "[G H £]" as ">(%Hpa & H & G)".
    { rewrite (pctx_kind_uniq K κ) //.
      iMod (union_uofty_fold_uniq_gen tyl os κ _ (λ z, z = y ∧
          upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) os ∧
          uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) os))
        with "LFT PROPH UNIQ [] [] G £ H") as (? (<- & Hp & Hap)) "[H $]"; [|done| | |].
      + iIntros (Hp Hap d' g' fbs) "[Gho B]". iExists y. by iFrame.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend.
      + iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [by iApply pctx_ulft_uend_fold_l|].
        rewrite lty_fold_union_uofty. iApply guards_refl.
      + iModIntro. iSplit; [done|]. by iFrame. }
    iModIntro. iSplit; [done|]. iExists tπh. iSplit; [done|]. rewrite (pctx_kind_uniq K κ) //.
    iFrame.
  Qed.

  Lemma vplace_conv_union_unfold {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) (tyl: typel 𝔄l) vm :
    uapart UL 𝔄l vm →
    vplace_conv_gen (ℭl:=[]) K (OfTy (union_ty UL tyl)) (UnionLty UL tyl (uleaves tyl vm))
      (λ _, True) (λ y _, upat_p y.2 = vm) True.
  Proof.
    intros Hap. split; [first [apply hole_xok_of_eq; by rewrite /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]|].
    iIntros (_ xl x ζm dh gh D tid lh tπh bkh G E _ Hvm ? HE ?? Hv ?)
      "#LFT #PROPH #UNIQ _ #Wf #Gk G _ _ _ H".
    set y := pctx_get K x.
    have Hl : length vm = length 𝔄l by rewrite -Hvm upat_p_length.
    have Hp : upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm).
    { by rewrite hcmap_usel. }
    rewrite hole_bown_unfat //.
    iMod (hole_union_unfold K tyl vm x ζm with "LFT PROPH UNIQ Wf [] G H") as (Hok) "[H G]";
      [done|by rewrite hcmap_usel|trans (lazyE ∪ ↑timeN); [set_solver|done]| |].
    { iApply (guards_transitive with "Gk"). iApply pctx_ulft_lft. }
    iModIntro. iSplit; [done|]. iExists [], 1%Qp, tπh.
    iSplitR; [by iApply prfn_sem_sized|]. iSplit.
    { iPureIntro. intros ζl _. rewrite /uleaves (lty_rfn_union_uofty _ _ _ _ _ Hp). apply prfn_rsv_uin. }
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". rewrite hole_bown_unfat //. iFrame.
  Qed.

  (** (U): the leaf of a union is unfolded into the union of the leaves of its valid entries
      (those of [vm], a spec precondition); the valid fields of [vm] that may embed cells are
      apart from the other valid fields of [vm] ([uapart]). *)
  Lemma type_unfold_vplace_union_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) (vm: list bool) :
    uapart UL 𝔄l vm →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))])
      (λ post '-[x], λ mask π, upat_p (pctx_get K x.1).2 = vm ∧ post -[x] mask π).
  Proof.
    intros Hap Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ y, upat_p y.2 = vm)); last first.
    { intros _. split_and!; [done|apply lty_fold_union_leaves|
        apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty|
        intros Hw; apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|done]|
        |intros post x mask π [HP Hp]; split; [done|intros _; exact Hp]].
      intros y _ Hvm. apply lty_vin_union_leaves. intros j Hj. apply upat_p_lookup_true. by rewrite Hvm. }
    intros HNS. eapply typed_instr_tr_impl; [|apply (type_change_vplace_gen_instr E L I p K
      (OfTy (union_ty UL tyl)) (UnionLty UL tyl (uleaves tyl vm)) +[] +[] -[] (λ _, True)
      (λ y _, upat_p y.2 = vm) True)].
    - intros post [x []] mask π (HP & Hpost). split; [done|]. by intros _.
    - done.
    - apply lty_fold_union_leaves.
    - done.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty.
    - apply lty_blk_ok_nil, pat_blk_union_uofty.
    - by apply pctx_hnsl_nslice.
    - intros H. apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|done].
    - by iIntros.
    - by apply vplace_conv_union_unfold.
    - by iIntros.
  Qed.

  Lemma type_unfold_oplace_union_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (vm: list bool) :
    uapart UL 𝔄l vm →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uleaves tyl vm))])
      (λ post '-[x], λ mask π, upat_p (pctx_get K x.1.2).2 = vm ∧ post -[x] mask π).
  Proof. intros. by apply (type_unfold_vplace_union_instr _ _ _ _ (POwn n K)). Qed.

  Lemma vplace_conv_union_fold {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l) os :
    vplace_conv K κx (UnionLty UL tyl (uofty os)) (OfTy (union_ty UL (uftys tyl os))) (=).
  Proof.
    split; [first [apply hole_xok_of_eq; by rewrite ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite ?lty_excl_union_uofty ?lty_xexcl_union_uofty]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E _ ? HE ?? Hv ?) "#LFT #PROPH #UNIQ _ #Wf #Gk G _ £ _ H".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    rewrite hole_bown_unfat //.
    iMod (hole_union_fold with "LFT PROPH UNIQ Wf Gk G £ H") as (_ tπh' Hok) "[H G]"; [set_solver|].
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh'. iSplit; [done|].
    iSplitR; [by iApply prfn_sem_sized|]. iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplit; [done|]. iSplitR; [done|]. iIntros "_ !>". rewrite hole_bown_unfat //. iFrame.
  Qed.

  Lemma type_fold_vplace_union_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoRes K} `{!PctxVRoot K} (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uofty os))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL (uftys tyl os)))])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. apply (type_change_vplace_view _ _ _ _ K _ _ (λ _, True)); last first.
    { intros _. split_and!; [done|by rewrite lty_fold_union_uofty|
        apply lty_num_receipts_le_of_eq; symmetry; apply lty_num_receipts_union_uofty|
        apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|done|
        intros post x mask π Hp; split; [done|intros _; exact Hp]]. }
    intros ?. eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=));
      [by apply lctx_lft_alive_static_r|by rewrite lty_fold_union_uofty|done|
       apply lty_num_receipts_le_of_eq; symmetry; apply lty_num_receipts_union_uofty|done|by apply pctx_hnsl_nslice|
       apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       by intros ?? ->|by apply vplace_conv_union_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_fold_oplace_union_instr {UL 𝔄l 𝔄} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uofty os))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL (uftys tyl os)))])
      (λ post '-[x], post -[x]).
  Proof. intros. by apply (type_fold_vplace_union_instr _ _ _ _ (POwn n K)). Qed.

  (** ** Invalidating a field (I), (IL) *)

  Lemma vplace_conv_union_drop {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l) vm
      (j: fin (length 𝔄l)) :
    syn_nocell (𝔄l !!ₗ j) →
    vplace_conv K κx (UnionLty UL tyl (uleaves tyl vm))
      (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))
      (λ y y', y' = (y.1, pset y.2 j None)).
  Proof.
    intros Hn.
    have Hp' : ∀ y: ~~(unionₛ UL 𝔄l), upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) →
      upat_p (pset y.2 j None) =
        hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl (<[fin_to_nat j:=false]> vm)).
    { intros y Hp. by rewrite upat_p_pset_none hcmap_usel_insert_false Hp. }
    have Hap' : uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)) →
      uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl (<[fin_to_nat j:=false]> vm))).
    { rewrite hcmap_usel_insert_false. apply uapart_insert_false. }
    destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { apply vplace_conv_sized; [first [apply hole_xok_of_eq; by rewrite /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ #Wf _ G _ _ _ H".
      have HbE : ↑bkN ⊆ E by etrans; [apply bkN_lazyE|]; etrans; [|exact HE]; set_solver.
      rewrite (pctx_kind_owned K) //. cbn [hole_bown]. set y := pctx_get K x.
      rewrite /uleaves. iMod (union_uofty_fold_b with "Wf H") as (fbs (Hp & Hap & Ht)) "L"; [done|].
      set y' : ~~(unionₛ UL 𝔄l) := (y.1, pset y.2 j None).
      rewrite uftys_usel. iDestruct (union_leaf_drop_b with "L") as "L"; [done|].
      iMod (union_uofty_unfold_b _ _ false false false _ tyl (usel tyl (<[fin_to_nat j:=false]> vm)) y'
        ζm (pctx_vpath K) with "Wf [L]") as "N"; [done|by apply Hp'|by apply Hap'|by rewrite uftys_usel|].
      have Hr := lty_rfn_union_uofty tyl _ y ζm (pctx_vpath K) Hp.
      have Hr' := lty_rfn_union_uofty tyl _ y' ζm (pctx_vpath K) (Hp' y Hp).
      iModIntro. iExists y', [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; rewrite Hr'; apply prfn_rsv_uin|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes;
          [intros π; by rewrite (proj1 (Ht π))| |apply hole_rpin_leaf].
        intros n' π. by rewrite Hr Hr' !prfn_bmask_uin. }
      iSplitR; [done|]. iIntros "_ !>". iFrame. }
    apply vplace_conv_of_uniq; [by eexists|]. apply vplace_uconv_sized.
    iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ £ _ H".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    set y := pctx_get K x.
    set y' : ~~(unionₛ UL 𝔄l) := (y.1, pset y.2 j None).
    set lt' := UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)).
    iAssert (|={E}=> ⌜upat_p y'.2 = hcmap (λ _ o, bool_decide (is_Some o))
        (usel tyl (<[fin_to_nat j:=false]> vm))⌝ ∗
      ltype_own_cp false false lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
        (lty_rfn lt' y' ζm (pctx_vpath K)) dh gh tid lh ∗ G)%I
      with "[G H £]" as ">(%Hp'' & H & G)".
    { rewrite (pctx_kind_uniq K κ) //.
      iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ".
      { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend. }
      iMod (union_uofty_fold_uniq_gen tyl (usel tyl vm) κ _
        (λ z, z = y' ∧ upat_p y.2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) ∧
          uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)))
        with "LFT PROPH UNIQ Gκ [] G £ H") as (z (-> & Hp & Hap)) "[H G]"; [|set_solver| |].
      - iIntros (Hp Hap d' g' fbs) "[Gho B]". iExists y'. iSplit; [done|]. iSplitL "Gho".
        + iApply (union_ty_own_laterN_drop _ _ 0 j with "Gho").
        + by iApply bytes_frz_union_drop.
      - iApply (guards_transitive with "Gk").
        iApply llftl_incl_trans; [by iApply pctx_ulft_uend_fold_l|]. rewrite /uleaves lty_fold_union_uofty. iApply guards_refl.
      - rewrite uftys_usel.
        iMod (union_leaves_unfold_uniq tyl (<[fin_to_nat j:=false]> vm) κ _ y' ζm (pctx_vpath K)
          with "LFT PROPH UNIQ Gκ G H") as "[H G]"; [by apply Hp'|by apply Hap'| |].
        { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
        iModIntro. iFrame. iPureIntro. by apply Hp'. }
    have Hr' := lty_rfn_union_uofty tyl _ y' ζm (pctx_vpath K) Hp''.
    iModIntro. iExists y', [], 1%Qp. iSplit; [done|].
    iSplit; [iPureIntro; intros ??; rewrite /lt' /uleaves Hr'; apply prfn_rsv_uin|].
    iSplitR; [done|]. iIntros "_ !>". iFrame.
  Qed.

  (** (I): the valid field [j] of a union of leaves is invalidated, if it has no cells; its
      entry becomes [None] (the bytes stay, its ghost ownership is leaked; in [Uniq] mode the
      body of the borrow is switched to the new value). *)
  Lemma type_union_invalidate_vplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (vm: list bool) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
      (λ post '-[x], post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
  Proof.
    intros Hn Alv. eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _
      (λ y y', y' = (y.1, pset y.2 j None)))].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & -> & Hx).
      simpl in *. by subst.
    - by apply lctx_lft_alive_static_r.
    - by rewrite !lty_fold_union_leaves.
    - done.
    - by rewrite !(lty_num_receipts_union_uofty _ _ (union_ty UL tyl)).
    - apply lty_blk_ok_nil, pat_blk_union_uofty.
    - by apply pctx_hnsl_nslice.
    - intros H. apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|].
      apply (lty_wfg_fold_ofty _ (UnionLty UL tyl (uleaves tyl vm))); [by intros []|done|exact H].
    - intros ?? ->. apply syn_pmeta_eq_sized.
    - by apply vplace_conv_union_drop.
  Qed.

  Lemma type_union_invalidate_oplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (vm: list bool) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uleaves tyl vm))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
      (λ post '-[x], post -[((x.1.1, pctx_set K x.1.2 ((pctx_get K x.1.2).1,
        pset (pctx_get K x.1.2).2 j None)), x.2)]).
  Proof. intros. by apply (type_union_invalidate_vplace_instr _ _ _ _ (POwn n K)). Qed.

  Lemma vplace_conv_union_leaf_drop {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l)
      (j: fin (length 𝔄l)) :
    syn_nocell (𝔄l !!ₗ j) →
    vplace_conv K κx (OfTy (union_ty UL tyl)) (OfTy (union_ty UL tyl))
      (λ y y', y' = (y.1, pset y.2 j None)).
  Proof.
    intros Hn. destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { apply vplace_conv_sized; [done|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown]. set y := pctx_get K x.
      iModIntro. iExists (y.1, pset y.2 j None), [], 1%Qp, tπh. iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [done| |by apply hole_rpin_same_marks].
        intros n' π. by rewrite !prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G".
      iEval (cbn [ltype_obownb lty_pat lty_rfn]) in "H". iEval (cbn [ltype_obownb lty_pat lty_rfn]).
      by iApply union_leaf_drop_b. }
    apply vplace_conv_of_uniq; [by eexists|]. apply vplace_uconv_sized.
    iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ H".
    set y := pctx_get K x.
    set y' : ~~(unionₛ UL 𝔄l) := (y.1, pset y.2 j None).
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ".
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    rewrite (pctx_kind_uniq K κ) //.
    (* The body of the borrow is at the new value: its payload is the same. *)
    iDestruct "H" as (? idx -> _) "Body".
    iMod (uniq_body_acc_lazy with "LFT UNIQ Gκ Body G") as "(P & ⧗1 & Close)";
      [trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]|].
    iSpecialize ("Close" $! y' dh gh with "[%] [P] ⧗1"); [apply syn_pmeta_eq_sized| |].
    { iNext. iDestruct "P" as "[Pt U]". iSplitL "Pt".
      { rewrite !rbytes_sized /cbytes. iDestruct (bytes_own_frz with "Pt") as (B) "Pt".
        iApply bytes_own_frz. iExists B. by iApply bytes_frz_union_drop. }
      iApply (guarded_upd_mono with "[] U"). iIntros "[$ Gho] !>".
      iApply (union_ty_own_laterN_drop _ _ 0 j with "Gho"). }
    iMod (fupd_mask_mono with "Close") as "[Body G]"; [trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]|].
    iModIntro. iExists y', [], 1%Qp. iSplit; [done|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". iExists y', idx. iFrame "Body".
    iPureIntro. split; [done|]. split; [apply syn_pmeta_eq_sized|]. by rewrite syn_pmeta_sized.
  Qed.

  (** (IL): the same on the leaf of the union. *)
  Lemma type_union_invalidate_leaf_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
  Proof.
    intros Hn Alv. eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _
      (λ y y', y' = (y.1, pset y.2 j None)))]; [|by apply lctx_lft_alive_static_r|done..| |by intros ? |intros ?? ->; apply syn_pmeta_eq_sized|
      by apply vplace_conv_union_leaf_drop].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & -> & Hx).
      simpl in *. by subst.
    - by apply pctx_hnsl_nslice.
  Qed.

  Lemma type_union_invalidate_leaf_oplace_instr {UL 𝔄l 𝔄} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], post -[((x.1.1, pctx_set K x.1.2 ((pctx_get K x.1.2).1,
        pset (pctx_get K x.1.2).2 j None)), x.2)]).
  Proof. intros. by apply (type_union_invalidate_leaf_vplace_instr _ _ _ _ (POwn n K)). Qed.

  (** (IL-c): the field [j] of the leaf of a union, whose type may have cells, is invalidated
      below no union field with valid siblings ([PctxUExcl K]; also below unique borrows):
      the cells of a valid entry [j] are moved out and leaked, the bytes of the field become
      the bytes [fb] ([ufield_forget]), which are written into the records above the leaf
      ([pctx_bset]), and entry [j] becomes [None]. *)
  Lemma type_union_invalidate_leaf_cell_vplace_instr {UL 𝔄l 𝔄} E L I p
      (K: pctx (unionₛ UL 𝔄l) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l)
      (j: fin (length 𝔄l)) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get K x.1) fb →
        post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb,
          pset (pctx_get K x.1).2 j None)) (union_offset UL 𝔄l j) fb, x.2)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [x []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [Tp _] Obs".
    destruct x as [x₀ ζm].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwfp D) "(#⧖ & ⧗p & Own)".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken ((3 * D + 5) + 1) with "£") as "[£a £g]"; [rewrite /advance_credits; nia|].
    iMod (vplace_leaf_acc K (union_ty UL tyl) x₀ ζm D tid v _ (fractional.half γh)
      with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh bss) "(% & G' & -> & (%Hdh & %Hgh & %Hin) & _ & (%B & %Hag & Pt) & Gho & P & Cl)";
      [done|solve_ndisj|].
    iDestruct (bytes_frz_length with "Pt") as %HlB. rewrite syn_bsize_union in HlB.
    iMod (bytes_frz_union_forget_field with "GC £g Pt") as (fb Hfb) "Pt"; [solve_ndisj|].
    set y' : ~~(unionₛ UL 𝔄l) :=
      (union_merge UL 𝔄l (pctx_get K x₀).1 j fb, pset (pctx_get K x₀).2 j None).
    iDestruct (union_ty_own_laterN_drop_at _ _ 0 j (union_merge UL 𝔄l (pctx_get K x₀).1 j fb)
      with "Gho") as "Gho".
    iMod ("Cl" $! y' _ dh gh D with "[%] ⧖ G' P Pt Gho") as "[Own H1]"; [lia|].
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    (* The records above the leaf agree with its old bytes. *)
    have Hx' : pctx_bset K (pctx_set K x₀ y') 0 (list_inserts (union_offset UL 𝔄l j) fb B) =
        pctx_bset K (pctx_set K x₀ y') (union_offset UL 𝔄l j) fb.
    { rewrite !pctx_bset_set //. destruct Hag as (_ & Hag & _). rewrite (Hag (union_offset UL 𝔄l j) fb) //.
      destruct Hfb as [Hlfb _]. have := union_offset_bound UL 𝔄l j. rewrite Hlfb HlB. lia. }
    iDestruct (vplace_at_close K _ (pctx_bset K (pctx_set K x₀ y') 0
      (list_inserts (union_offset UL 𝔄l j) fb B)) _ D with "⧖ ⧗p [Own]") as "Own"; [done| |].
    { rewrite pctx_get_bset pctx_get_set // pctx_bset_set // pctx_vrfn_set //. by apply pctx_in_bset. }
    rewrite Hx'.
    iDestruct (vplace_at_own_intro with "Own") as "Own".
    wp_seq. wp_seq. wp_seq.
    iExists -[(pctx_bset K (pctx_set K x₀ y') (union_offset UL 𝔄l j) fb, ζm)].
    iFrame "L I". iSplitR "Obs". { iSplit; [|done]. iExists _. by iFrame. }
    iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ.
  Qed.

  Lemma type_union_invalidate_leaf_cell_oplace_instr {UL 𝔄l 𝔄} E L I p n
      (K: pctx (unionₛ UL 𝔄l) 𝔄) `{!PctxNoShr K} `{!PctxUExcl K} (tyl: typel 𝔄l)
      (j: fin (length 𝔄l)) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get (POwn n K) x.1) fb →
        post -[(pctx_bset (POwn n K) (pctx_set (POwn n K) x.1
          (union_merge UL 𝔄l (pctx_get (POwn n K) x.1).1 j fb, pset (pctx_get (POwn n K) x.1).2 j None))
          (union_offset UL 𝔄l j) fb, x.2)] mask π).
  Proof.
    intros. have ? : PctxUExcl (POwn n K) by exact PctxUExcl0.
    by apply (type_union_invalidate_leaf_cell_vplace_instr _ _ _ _ (POwn n K)).
  Qed.

  (** ** Validating a field at the bytes of the union (a transmute)

      The value [z] of field [j] is valid at the chunks of the union [y] ([uvalid_at]) when the
      union value with entry [j] at [z] is a valid value: the bytes of the chunks at the range
      of field [j] decode to the value of [z] ([union_val]: each [Some] entry is the value its
      field decodes to). *)
  Definition uvalid_at {UL 𝔄l} (y: ~~(unionₛ UL 𝔄l)) (j: fin (length 𝔄l)) (z: ~~(𝔄l !!ₗ j)) : Prop :=
    is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (y.1, pset y.2 j (Some z))).

  (** The relation of a validation: entry [j] at some valid value, or (if there is none) no
      change. *)
  Definition uvalid_rel {UL 𝔄l} (j: fin (length 𝔄l)) (y y': ~~(unionₛ UL 𝔄l)) : Prop :=
    (∃ z, uvalid_at y j z ∧ y' = (y.1, pset y.2 j (Some z))) ∨ ((¬ ∃ z, uvalid_at y j z) ∧ y' = y).

  Lemma syn_fval_union_pset_some {UL 𝔄l} cs (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) j z :
    syn_nocell (𝔄l !!ₗ j) → is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs)) →
    is_Some (syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, pset xs j (Some z))) →
    syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, pset xs j (Some z)) = syn_fval (𝔄:=unionₛ UL 𝔄l) (cs, xs).
  Proof.
    intros Hn Hv Hv'. rewrite -(syn_fval_union_pset_none cs xs j) //.
    rewrite -(syn_fval_union_pset_none cs (pset xs j (Some z)) j) //. by rewrite pset_pset.
  Qed.

  Lemma union_ty_own_laterN_set {𝔄l} UL (tyl: typel 𝔄l) m j (y: ~~(unionₛ UL 𝔄l)) z d g tid :
    (⊢ (tyl +!! j).(ty_gho_own) z d g tid) →
    ▷^m (union_ty UL tyl).(ty_gho_own) y d g tid ⊢
    ▷^m (union_ty UL tyl).(ty_gho_own) (y.1, pset y.2 j (Some z)) d g tid.
  Proof.
    destruct y as [cs xs]. iIntros (Hz) "G". iDestruct (union_ty_own_laterN_split with "G") as "G".
    iApply union_ty_own_laterN_all. iApply (big_sepL_mono with "G"). iIntros (k j' _) "H".
    cbn [snd]. destruct (decide (j' = j)) as [->|Hne].
    - rewrite (pset_lookup (F:=λ 𝔅, option (~~𝔅))) /oprop. iApply bi.laterN_intro. iApply Hz.
    - by rewrite (pset_lookup_ne (F:=λ 𝔅, option (~~𝔅))).
  Qed.

  (** The leaf of a union with the cell-free entry [j] set to a valid value (at any backend). *)
  Lemma union_leaf_set_b bk m {UL 𝔄l} (tyl: typel 𝔄l) j (y: ~~(unionₛ UL 𝔄l)) z tπ d g tid l :
    syn_nocell (𝔄l !!ₗ j) → (∀ d g tid, ⊢ (tyl +!! j).(ty_gho_own) z d g tid) → uvalid_at y j z →
    bleaf (leaf_bownb bk false m (union_ty UL tyl) PatLeaf) (inl (PlaceIn y)) tπ d g tid l ⊢
    bleaf (leaf_bownb bk false m (union_ty UL tyl) PatLeaf)
      (inl (PlaceIn ((y.1, pset y.2 j (Some z)) : ~~(unionₛ UL 𝔄l)))) tπ d g tid l.
  Proof.
    iIntros (Hn Hz Hv) "(%bπ & %Ht & %y' & %fbs & -> & %Hb & B & Gho)".
    iExists bπ. iSplit; [done|]. iExists (y.1, pset y.2 j (Some z)), fbs. iSplit; [done|].
    iSplit; [done|]. rewrite /ofty_owned_atb !bkfrz_b !bytes_frz_b_g. iDestruct "B" as "[$ B]".
    iSplitL "B".
    - iDestruct (bytes_frz_g_fval with "B") as %[fv Hfv]. rewrite -ty_fval_eq in Hfv.
      rewrite (bytes_frz_g_fval_eq _ l y (y.1, pset y.2 j (Some z))); [done|].
      destruct y as [cs xs]. symmetry. apply syn_fval_union_pset_some; [done|by eexists|done].
    - iApply (union_ty_own_laterN_set _ _ _ _ _ _ _ _ _ (Hz _ _ _) with "Gho").
  Qed.

  Lemma bytes_frz_union_set {UL 𝔄l} (T: type (unionₛ UL 𝔄l)) j (y: ~~(unionₛ UL 𝔄l)) z l fbs :
    syn_nocell (𝔄l !!ₗ j) → uvalid_at y j z →
    bytes_frz T l y fbs ⊢ bytes_frz T l (y.1, pset y.2 j (Some z)) fbs.
  Proof.
    iIntros (Hn Hv) "B". iDestruct (bytes_frz_fval with "B") as %[fv Hfv].
    rewrite -ty_fval_eq in Hfv. rewrite (bytes_frz_fval_eq T l y (y.1, pset y.2 j (Some z))); [done|].
    rewrite -!ty_fval_eq. destruct y as [cs xs].
    symmetry. apply syn_fval_union_pset_some; [done|by eexists|done].
  Qed.

  Lemma vplace_conv_union_leaf_validate {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l)
      (j: fin (length 𝔄l)) :
    syn_nocell (𝔄l !!ₗ j) → (∀ z d g tid, ⊢ (tyl +!! j).(ty_gho_own) z d g tid) →
    vplace_conv K κx (OfTy (union_ty UL tyl)) (OfTy (union_ty UL tyl)) (uvalid_rel j).
  Proof.
    intros Hn Hz. destruct (pctx_uend K) as [κ|] eqn:Hu; last first.
    { apply vplace_conv_sized; [done|].
      iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
      rewrite (pctx_kind_owned K) //. cbn [hole_bown]. set y := pctx_get K x.
      destruct (classic (∃ z, uvalid_at y j z)) as [[z Hv]|Hnv]; last first.
      { iModIntro. iExists y, [], 1%Qp, tπh. iSplit; [iPureIntro; right; by split|].
        iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
        { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [done| |by apply hole_rpin_same_marks].
          intros n' π. by rewrite !prfn_bmask_inl. }
        iSplitR; [done|]. iIntros "_ !>". iFrame. }
      iModIntro. iExists (y.1, pset y.2 j (Some z)), [], 1%Qp, tπh.
      iSplit; [iPureIntro; left; by exists z|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [done| |by apply hole_rpin_same_marks].
        intros n' π. by rewrite !prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G".
      iEval (cbn [ltype_obownb lty_pat lty_rfn]) in "H". iEval (cbn [ltype_obownb lty_pat lty_rfn]).
      iApply (union_leaf_set_b with "H"); [done|intros; apply Hz|done]. }
    apply vplace_conv_of_uniq; [by eexists|]. apply vplace_uconv_sized.
    iIntros (x ζm dh gh D tid lh G E ? HE ???) "#LFT #PROPH #UNIQ _ #Gk G _ _ _ H".
    set y := pctx_get K x.
    destruct (classic (∃ z, uvalid_at y j z)) as [[z Hv]|Hnv]; last first.
    { iModIntro. iExists y, [], 1%Qp. iSplit; [iPureIntro; right; by split|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
      iSplitR; [done|]. iIntros "_ !>". iFrame. }
    set y' : ~~(unionₛ UL 𝔄l) := (y.1, pset y.2 j (Some z)).
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ".
    { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend. }
    rewrite (pctx_kind_uniq K κ) //.
    (* The body of the borrow is at the new value: its payload is the same. *)
    iDestruct "H" as (? idx -> _) "Body".
    iMod (uniq_body_acc_lazy with "LFT UNIQ Gκ Body G") as "(P & ⧗1 & Close)";
      [trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]|].
    iSpecialize ("Close" $! y' dh gh with "[%] [P] ⧗1"); [apply syn_pmeta_eq_sized| |].
    { iNext. iDestruct "P" as "[Pt U]". iSplitL "Pt".
      { rewrite !rbytes_sized /cbytes. iDestruct (bytes_own_frz with "Pt") as (B) "Pt".
        iApply bytes_own_frz. iExists B. by iApply bytes_frz_union_set. }
      iApply (guarded_upd_mono with "[] U"). iIntros "[$ Gho] !>".
      iApply (union_ty_own_laterN_set _ _ 0 j _ _ _ _ _ (Hz _ _ _ _) with "Gho"). }
    iMod (fupd_mask_mono with "Close") as "[Body G]"; [trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]|].
    iModIntro. iExists y', [], 1%Qp. iSplit; [iPureIntro; left; by exists z|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". iExists y', idx. iFrame "Body".
    iPureIntro. split; [done|]. split; [apply syn_pmeta_eq_sized|]. by rewrite syn_pmeta_sized.
  Qed.

  (** (V): validate the cell-free field [j] of the leaf of a union at the bytes of its chunks
      (a transmute, as MiniRust's read of a union field other than the one written): entry [j]
      becomes [Some z] for a value [z] of field [j] valid at the chunks ([uvalid_at]; a spec
      precondition: there is one), if the field type has no ghost ownership ([GhostTrivial], e.g. integers and
      structs of integers); the bytes stay (in [Uniq] mode the body of the borrow is switched
      to the new value). The field is then read by (U) and the generic read. *)
  Lemma type_union_validate_leaf_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) → GhostTrivial (tyl +!! j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], λ mask π, (∃ z, uvalid_at (pctx_get K x.1) j z) ∧
        ∀ z, uvalid_at (pctx_get K x.1) j z →
          post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j (Some z)), x.2)] mask π).
  Proof.
    intros Hn Hgt Alv. have Hz : ∀ z d g tid, ⊢ (tyl +!! j).(ty_gho_own) z d g tid by apply Hgt.
    eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _
      (uvalid_rel j))]; [|by apply lctx_lft_alive_static_r|done..| |by intros ? |
      intros ?? [(? & _ & ->)|[_ ->]]; apply syn_pmeta_eq_sized|by apply vplace_conv_union_leaf_validate].
    - intros post [[x₀ ζm] []] mask π [Hex Hπ] [x₀' ζm'] Hζ Hin (y' & [(z & Hv & ->)|[Hnv _]] & Hx).
      + simpl in *. subst. by apply Hπ.
      + by destruct Hnv.
    - by apply pctx_hnsl_nslice.
  Qed.

  Lemma type_union_validate_leaf_oplace_instr {UL 𝔄l 𝔄} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (j: fin (length 𝔄l)) :
    NoCell (𝔄l !!ₗ j) → GhostTrivial (tyl +!! j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x], λ mask π, (∃ z, uvalid_at (pctx_get K x.1.2) j z) ∧
        ∀ z, uvalid_at (pctx_get K x.1.2) j z →
          post -[((x.1.1, pctx_set K x.1.2 ((pctx_get K x.1.2).1, pset (pctx_get K x.1.2).2 j (Some z))),
            x.2)] mask π).
  Proof. intros. by apply (type_union_validate_leaf_vplace_instr _ _ _ _ (POwn n K)). Qed.

  (** A fold over the entries of a union that ignores entry [i] is the fold without it. *)
  Lemma popt_fold_offset_pset_none {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A}
      offsets (xl: plist (λ X, option (F X)) Xl) (i: fin (length Xl)) b :
    (∀ a acc, xl -!! i = Some a → f _ (nth (fin_to_nat i) offsets 0%nat) a acc = acc) →
    popt_fold_offset f offsets (pset xl i None) b = popt_fold_offset f offsets xl b.
  Proof.
    induction Xl as [|X Xl IH] in offsets, xl, i |- *; [inv_fin i|]. destruct xl as [o xl].
    inv_fin i.
    - intros H. simpl. destruct o as [a|]; [|done].
      have := H a (popt_fold_offset f (tail offsets) xl b) eq_refl. by destruct offsets.
    - intros i H. simpl. rewrite (IH _ _ i); [done|].
      intros a acc Ha. have Hf := H a acc Ha. have E : ∀ k, nth k (@nil nat) 0%nat = 0%nat by intros [|k].
      destruct offsets as [|o' offsets]; [cbn [tail] in *; rewrite E; rewrite E in Hf; exact Hf|exact Hf].
  Qed.

  (** The number of elements of [l] that satisfy [Q] or are [j], for [j ∈ l], [¬ Q j]. *)
  Lemma filter_or_not_elem_of {A} `{!EqDecision A} (Q: A → Prop) `{!∀ x, Decision (Q x)}
      (l: list A) (j: A) :
    j ∉ l → filter (λ x, Q x ∨ x = j) l = filter Q l.
  Proof.
    induction l as [|x l IH]; [done|]. intros [Hx Hl]%not_elem_of_cons. rewrite !filter_cons IH //.
    destruct (decide (Q x)); [rewrite decide_True; [done|by left]|rewrite decide_False; [done|naive_solver]].
  Qed.

  Lemma length_filter_or_eq {A} `{!EqDecision A} (Q: A → Prop) `{!∀ x, Decision (Q x)}
      (l: list A) (j: A) :
    NoDup l → j ∈ l → ¬ Q j →
    length (filter (λ x, Q x ∨ x = j) l) = S (length (filter Q l)).
  Proof.
    induction l as [|x l IH]; [by intros _ []%elem_of_nil|].
    intros [Hx Hl]%NoDup_cons Hj Hq. rewrite !filter_cons.
    destruct (decide (x = j)) as [->|Hne].
    - rewrite decide_True; [|by right]. rewrite decide_False //. simpl. f_equal.
      by rewrite filter_or_not_elem_of.
    - apply elem_of_cons in Hj as [->|Hj]; [done|].
      destruct (decide (Q x)) as [Hqx|Hqx].
      + rewrite decide_True; [|by left]. simpl. by rewrite IH.
      + rewrite decide_False; [|naive_solver]. by apply IH.
  Qed.

  (** A field that covers the byte [k] is not valid any more: one field less covers it. *)
  Lemma ucover_insert_false UL 𝔄l (vm: list bool) (j: fin (length 𝔄l)) k :
    vm !! fin_to_nat j = Some true →
    ucover UL 𝔄l vm k = ((if bytes_backend.in_range (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k
      then 1 else 0) + ucover UL 𝔄l (<[fin_to_nat j:=false]> vm) k)%nat.
  Proof.
    intros Hj. rewrite /ucover /bytes_backend.in_range.
    set Q := (λ i: fin (length 𝔄l), <[fin_to_nat j:=false]> vm !! fin_to_nat i = Some true ∧
      union_offset UL 𝔄l i ≤ k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat.
    have HQj : ¬ Q j by rewrite /Q list_lookup_insert; [intros [[=] _]|apply lookup_lt_Some in Hj].
    have HQ : ∀ i: fin (length 𝔄l), i ≠ j →
      (vm !! fin_to_nat i = Some true ∧
        union_offset UL 𝔄l i ≤ k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat ↔ Q i.
    { intros i Hne. rewrite /Q list_lookup_insert_ne //. intros ?%fin_to_nat_inj. done. }
    case_bool_decide as Hr.
    - rewrite (list_filter_iff _ (λ i, Q i ∨ i = j)); last first.
      { intros i. destruct (decide (i = j)) as [->|Hne]; [naive_solver|]. rewrite HQ //. naive_solver. }
      rewrite length_filter_or_eq //; [apply NoDup_fin_enum|apply elem_of_fin_enum].
    - simpl. f_equal. apply list_filter_iff. intros i.
      destruct (decide (i = j)) as [->|Hne]; [|by apply HQ]. split; [naive_solver|done].
  Qed.

  Lemma uentries_rfn_hlist_set_none {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) ζm q
      (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) j :
    uentries_rfn (hlist_set lts j None) ζm q (pset xs j None) = pset (uentries_rfn lts ζm q xs) j None.
  Proof.
    apply plist_eq_lookup=> k. destruct (decide (k = j)) as [->|Hk].
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) uentries_rfn_lookup hlookup_hlist_set //.
    - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // !uentries_rfn_lookup
        hlookup_hlist_set_ne // (pset_lookup_ne (F:=λ 𝔅, option (~~𝔅))) //.
  Qed.

  Lemma uftys_hlist_set_none {𝔄l} (tyl: typel 𝔄l) (fos: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) i :
    uftys tyl (hlist_set fos i None) = hlist_set (uftys tyl fos) i (tyl +!! i).
  Proof.
    rewrite /uftys. induction tyl as [|𝔄 𝔄l ty0 tyl IH] in fos, i |- *; [inv_fin i|].
    inv_hlist fos=> o fos. inv_fin i; [done|]. intros i. simpl. by rewrite IH.
  Qed.

  (** The masks and chunks of a union do not depend on a valid entry without masks. *)
  Lemma prfn_bmask_union_pset_none {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) j n π :
    (∀ a, rs -!! j = Some a → prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π =
      replicate (syn_bsize (𝔄l !!ₗ j)) None) →
    prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, pset rs j None)) n π =
      prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) n π.
  Proof.
    intros H. cbn [prfn_bmask snd]. apply popt_fold_offset_pset_none. intros a acc Ha.
    rewrite H //. apply bmask_merge_none.
  Qed.

  Lemma prfn_uchunks_pset_none {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) j π :
    (∀ a, rs -!! j = Some a → prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π =
      replicate (syn_bsize (𝔄l !!ₗ j)) None) →
    prfn_uchunks (UL:=UL) rc (pset rs j None) π = prfn_uchunks (UL:=UL) rc rs π.
  Proof.
    intros H. rewrite /prfn_uchunks. apply popt_fold_offset_pset_none. intros a acc Ha.
    rewrite H //. apply uover_none.
  Qed.

  (** The storage of a union with the valid field [j] made invalid: the bytes of [j] that no
      other valid field covers are those of the byte state of the union, so those of its chunks
      (no valid field has a mask there, [union_msep]). *)
  Lemma union_frest_drop UL 𝔄l rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) vm fbs tπs tπ
      (j: fin (length 𝔄l)) fbj :
    vm !! fin_to_nat j = Some true → is_Some (rs -!! j) →
    length fbs = union_size UL 𝔄l →
    union_tpin UL 𝔄l fbs vm tπs tπ → union_frest UL 𝔄l rc vm fbs → union_cpins UL rc rs tπ →
    union_msep UL rs →
    (∀ a π, rs -!! j = Some a → prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π =
      replicate (syn_bsize (𝔄l !!ₗ j)) None) →
    (∀ π, tπs j π = bt_leaf fbj) → fbj = fslice (union_offset UL 𝔄l j) (𝔄l !!ₗ j) fbs →
    Forall is_plain fbj →
    union_frest UL 𝔄l rc (<[fin_to_nat j:=false]> vm) fbs.
  Proof.
    intros Hvj Hsj Hlen Htp [Hpl (B & HB & Hrc & HBk)] [Hcp _] Hms Hmj Htj Hfj Hpj.
    set o := union_offset UL 𝔄l j. set n := syn_bsize (𝔄l !!ₗ j).
    have Hbnd : (o + n ≤ length fbs)%nat by rewrite Hlen; apply union_offset_bound.
    have Hlj : length fbj = n by rewrite Hfj /fslice length_list_slice_le.
    have Hfree : ∀ k, ufree UL 𝔄l (<[fin_to_nat j:=false]> vm) k →
        ufree UL 𝔄l vm k ∨ (o ≤ k < o + n)%nat.
    { intros k Hk. destruct (decide (o ≤ k < o + n)%nat) as [?|Hr]; [by right|left].
      intros i Hi. destruct (decide (i = j)) as [->|Hne]; [done|]. apply Hk.
      rewrite list_lookup_insert_ne //. intros ?%fin_to_nat_inj. done. }
    have Hfjk : ∀ k, (o ≤ k < o + n)%nat → fbs !! k = fbj !! (k - o)%nat.
    { intros k Hk. rewrite Hfj /fslice lookup_list_slice decide_True; [|lia]. f_equal. lia. }
    have HBj : ∀ k, in_ranges (union_chs UL 𝔄l) k → (o ≤ k < o + n)%nat → B !! k = fbs !! k.
    { intros k Hin Hk. set π := (inhabitant: proph_asn). specialize (Hcp π).
      rewrite prfn_uchunks_map in Hcp.
      apply Exists_exists in Hin as ([co cn] & Hch & Hin). rewrite /minirust.in_range /= in Hin.
      apply elem_of_list_lookup_1 in Hch as [kk Hkk].
      destruct (lookup_lt_is_Some_2 B k) as [b Hb]; [lia|].
      have Hc : rc !! kk = Some (list_slice co cn B).
      { by rewrite Hrc /union_fchunks /fchunks list_lookup_fmap Hkk. }
      have Hcb : list_slice co cn B !! (k - co)%nat = Some b.
      { rewrite lookup_list_slice decide_True; [|lia]. rewrite -Hb. f_equal. lia. }
      have HT := fchunks_lookup_map _ _ _ _ Hcp kk (co, cn) _ (k - co)%nat b Hkk Hc Hcb.
      cbn [fst] in HT. replace (co + (k - co))%nat with k in HT by lia.
      rewrite popt_fold_uf_at_none in HT; last first.
      { intros i a Ha Hoi. change (nth (fin_to_nat i) (union_offsets UL 𝔄l) 0%nat)
          with (union_offset UL 𝔄l i) in *.
        destruct (decide (i = j)) as [->|Hne].
        - rewrite (Hmj a π Ha) lookup_replicate_2 //. lia.
        - apply (Hms j i a); [done|done|done|]. lia. }
      destruct (Htp π) as (_ & Hsl & _). have Hs := Hsl j Hvj. rewrite Htj /= in Hs.
      rewrite Hb Hfjk // -Hs /fslice -/o -/n lookup_list_slice decide_True; [|lia].
      replace (o + (k - o))%nat with k by lia. by rewrite HT. }
    split.
    - intros k fb Hk Hf. destruct (Hfree k Hf) as [Hf'|Hr]; [by apply (Hpl k fb)|].
      rewrite Hfjk // in Hk. by apply (Forall_lookup_1 _ _ _ _ Hpj Hk).
    - exists (list_inserts o fbj B). split; [by rewrite length_inserts|]. split.
      + rewrite Hrc /union_fchunks. apply fchunks_ext. intros k Hin.
        destruct (decide (o ≤ k < o + n)%nat) as [Hr|Hr].
        * rewrite list_lookup_inserts; [|rewrite Hlj; lia|lia].
          rewrite HBj // Hfjk //.
        * rewrite list_lookup_inserts_out //. rewrite Hlj. lia.
      + intros k Hk. destruct (Hfree k Hk) as [Hf'|Hr].
        * destruct (decide (o ≤ k < o + n)%nat) as [Hr|Hr].
          { exfalso. by apply (Hf' j Hvj). }
          rewrite list_lookup_inserts_out; [by apply HBk|]. rewrite Hlj. lia.
        * rewrite list_lookup_inserts; [|rewrite Hlj; lia|lia].
          by rewrite Hfjk.
  Qed.

  Lemma pat_nth_union_set_ne {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l)
      (j k: fin (length 𝔄l)) ol :
    k ≠ j → pat_nth (pat_sum (lty_pat (UnionLty UL tyl (hlist_set lts j ol)))) k =
      pat_nth (pat_sum (lty_pat (UnionLty UL tyl lts))) k.
  Proof.
    intros Hne. rewrite /pat_nth /= hcmap_hlist_set list_lookup_insert_ne //.
    intros ?%fin_to_nat_inj. done.
  Qed.

  (** The valid field [j] of an unfolded union with any other fields, an unblocked leaf of its
      type with no cells, is invalidated at the node: its tokens are retired (its bytes stay in
      the storage, at one count less) and its ghost ownership is leaked; the byte tree of the
      union does not change. *)
  Lemma union_node_drop_ofty_b bk o c v iv m {UL 𝔄l} (tyl: typel 𝔄l)
      (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) (y: ~~(unionₛ UL 𝔄l)) ζm q
      tπ d g tid l :
    lts +!! j = Some (OfTy (tyl +!! j)) → syn_nocell (𝔄l !!ₗ j) →
    ltype_obownb bk o c v iv (UnionLty UL tyl lts) m (lty_pat (UnionLty UL tyl lts))
      (lty_rfn (UnionLty UL tyl lts) y ζm q) tπ d g tid l ⊢
    ⌜upat_p y.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) lts ∧
      ∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝ ∗
    ltype_obownb bk o c v iv (UnionLty UL tyl (hlist_set lts j None)) m
      (lty_pat (UnionLty UL tyl (hlist_set lts j None)))
      (lty_rfn (UnionLty UL tyl (hlist_set lts j None)) (y.1, pset y.2 j None) ζm q) tπ d g tid l.
  Proof.
    iIntros (Hj Hnc) "N". destruct y as [rc ys]. cbn [fst snd]. rewrite !lty_rfn_union.
    cbn [fst snd]. iEval (cbn [fst snd]) in "N".
    set vm := hcmap (λ _ ol, bool_decide (is_Some ol)) lts.
    have Hvj : vm !! fin_to_nat j = Some true by rewrite /vm hcmap_lookup Hj.
    have Hvm' : hcmap (λ _ ol, bool_decide (is_Some ol)) (hlist_set lts j None) =
      <[fin_to_nat j := false]> vm by rewrite hcmap_hlist_set.
    destruct (decide (upat_p ys = vm)) as [Hp|Hn]; last first.
    { iEval (cbn [ltype_obownb fst snd]; rewrite /union_cnode decide_False //) in "N".
      by iDestruct "N" as "[]". }
    have Hp2 : upat_p (pset ys j None) = hcmap (λ _ ol, bool_decide (is_Some ol)) (hlist_set lts j None).
    { etrans; [apply (upat_p_pset_none ys j)|]. by rewrite Hp /vm hcmap_hlist_set. }
    rewrite (decide_True _ _ Hp2).
    iEval (rewrite (decide_True _ _ Hp)) in "N".
    have Hys : ∀ k, is_Some (ys -!! k) ↔ is_Some (lts +!! k) by apply upat_p_eq.
    destruct (proj2 (Hys j) (mk_is_Some _ _ Hj)) as [yj Hyj].
    rewrite uentries_rfn_hlist_set_none.
    set rs := uentries_rfn lts ζm q ys.
    have Hrj : rs -!! j = Some (inl (PlaceIn yj)) by rewrite /rs uentries_rfn_lookup Hj Hyj.
    have Hmj : ∀ a π, rs -!! j = Some a → prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π =
        replicate (syn_bsize (𝔄l !!ₗ j)) None.
    { intros a π. rewrite Hrj. intros [= <-]. apply prfn_bmask_inl. }
    have Hx : ults_excl (hlist_set lts j None) = ults_excl lts.
    { rewrite /ults_excl hcmap_hlist_set list_insert_id //. by rewrite hcmap_lookup Hj. }
    cbn [ltype_obownb]. rewrite /union_cnode.
    change (hmap _ lts) with (ults_bcs o c m lts).
    change (hmap _ (hlist_set lts j None)) with (ults_bcs o c m (hlist_set lts j None)).
    rewrite !ults_bcs_vm Hvm' -/vm Hx.
    iDestruct "N" as "(%Hpat & %Hap & %γ & %fbs & %tπs & (%Hlen & %Hal & %Htp & %Hfr & %Hcp &
      %Htd & %Hms & %Hxn) & %Hγ & #Sto & Sl & F)".
    iSplitR; [iPureIntro; split; [done|apply Hcp]|].
    rewrite (big_sepL_fin_enum_split j). iDestruct "F" as "[Cj F]".
    rewrite /uchild {1}/ults_bcs hmap_hlookup Hj Hrj (pat_nth_union _ _ _ _ _ Hj).
    cbn [ltype_obownb leaf_bownb lty_pat].
    iDestruct "Cj" as (bπ Ht x fbj ->) "(%Hb & B & _)".
    rewrite /ofty_owned_atb bkfrz_b bytes_frz_b_g. iDestruct "B" as "[T Fz]".
    iDestruct (bytes_frz_g_nocell_plain with "Fz") as %Hpj; [done|].
    iDestruct (bytes_frz_g_length with "Fz") as %Hlj.
    set o' := union_offset UL 𝔄l j. set n := syn_bsize (𝔄l !!ₗ j).
    have Hbnd : (o' + n ≤ length fbs)%nat by rewrite Hlen; apply union_offset_bound.
    have Hlj' : length fbj = n by rewrite Hlj.
    iDestruct (bkslots_agree with "Sl T") as %Hag; [lia|].
    have Hfj : fbj = fslice o' (𝔄l !!ₗ j) fbs.
    { apply list_eq=> k. rewrite /fslice lookup_list_slice. case_decide as Hk.
      - destruct (lookup_lt_is_Some_2 fbj k) as [fb Hfb]; [lia|]. rewrite Hfb. symmetry.
        by apply Hag.
      - rewrite lookup_ge_None_2 //. lia. }
    set X := union_excl UL 𝔄l (ults_excl lts).
    iAssert (bkslots γ l fbs (uslots UL 𝔄l (<[fin_to_nat j:=false]> vm) X))%I
      with "[Sl T]" as "Sl".
    { rewrite (bkslots_issue γ bk l fbs (uslots UL 𝔄l (<[fin_to_nat j:=false]> vm) X) o' n);
        [|lia|].
      - rewrite -/(fslice o' (𝔄l !!ₗ j) fbs) -Hfj. iFrame "T".
        rewrite (bkslots_ext γ l fbs _ (uslots UL 𝔄l vm X)); [done|]. intros i _.
        rewrite /uslots. case_decide; [by destruct (bytes_backend.in_range _ _ _)|].
        rewrite (ucover_insert_false UL 𝔄l vm j i Hvj). by destruct (bytes_backend.in_range _ _ _).
      - intros i Hi. rewrite /uslots. case_decide as HX; [|by eexists].
        destruct (lookup_lt_is_Some_2 fbj (i - o')%nat) as [fb Hfb]; [lia|].
        destruct (Hag _ _ Hfb) as [_ [k Hk]].
        replace (o' + (i - o'))%nat with i in Hk by lia.
        rewrite /uslots decide_True // in Hk. }
    iSplit; [iPureIntro; by rewrite upat_p_pset_none Hpat|].
    iSplit; [iPureIntro; by apply uapart_insert_false|].
    have Hvne : ∀ k: fin (length 𝔄l), k ≠ j →
        <[fin_to_nat j:=false]> vm !! fin_to_nat k = vm !! fin_to_nat k.
    { intros k Hne. apply list_lookup_insert_ne. intros ?%fin_to_nat_inj. done. }
    have Hvj' : <[fin_to_nat j:=false]> vm !! fin_to_nat j ≠ Some true.
    { rewrite list_lookup_insert; [done|]. by apply lookup_lt_Some in Hvj. }
    iExists γ, fbs, tπs. iSplit.
    { iPureIntro. split_and!; [done|done| | | | | |].
      - intros π. destruct (Htp π) as (H1 & H2 & H3). split; [done|]. split.
        + intros k Hk. destruct (decide (k = j)) as [->|Hne]; [done|]. apply H2.
          by rewrite -Hvne.
        + intros k Hk. destruct (decide (o' ≤ k < o' + n)%nat) as [Hr|Hr].
          * have Hs := H2 j Hvj. rewrite Ht Hb /= in Hs.
            have E1 : list_slice o' n (bt_bytes (tπ π)) !! (k - o')%nat = bt_bytes (tπ π) !! k.
            { rewrite lookup_list_slice decide_True; [|lia]. f_equal. lia. }
            rewrite -E1. change (list_slice o' n (bt_bytes (tπ π))) with
              (fslice o' (𝔄l !!ₗ j) (bt_bytes (tπ π))). rewrite Hs Hfj /fslice.
            rewrite lookup_list_slice decide_True; [|lia]. f_equal. lia.
          * apply H3. intros i Hi Hir. destruct (decide (i = j)) as [->|Hne]; [done|].
            apply (Hk i); [by rewrite Hvne|done].
      - apply (union_frest_drop UL 𝔄l rc rs vm fbs tπs tπ j fbj);
          first [done|by eexists|intros π; by rewrite Ht Hb].
      - split; intros π; [|by apply Hcp]. rewrite prfn_uchunks_pset_none; [apply Hcp|].
        intros a. by apply Hmj.
      - intros ζl Hd. apply Htd. intros k Hk. destruct (decide (k = j)) as [->|Hne].
        + apply (proph_dep_const_fun _ (bt_leaf fbj)). intros π. by rewrite Ht Hb.
        + apply Hd. by rewrite Hvne.
      - intros i k rk Hne Hi Hk. destruct (decide (k = j)) as [->|Hkj].
        { by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Hk. }
        rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hk.
        destruct (decide (i = j)) as [->|Hij].
        { rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Hi. by destruct Hi. }
        rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hi.
        by apply (Hms i k rk).
      - intros k ks Hk Hks. apply (Hxn k ks); [|done].
        destruct (decide (k = fin_to_nat j)) as [->|Hne].
        + rewrite list_lookup_insert // in Hk. by apply lookup_lt_Some in Hvj.
        + by rewrite list_lookup_insert_ne in Hk. }
    iSplit; [done|]. iFrame "Sto Sl".
    iEval (rewrite (big_sepL_fin_enum_split j)). iSplitR.
    { rewrite /uchild /ults_bcs hmap_hlookup hlookup_hlist_set.
      by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). }
    iApply (big_sepL_impl with "F"). iIntros "!>" (kk k _) "C". case_decide as Hkj; [done|].
    have Hpn := pat_nth_union_set_ne UL tyl lts j k None Hkj. cbn [lty_pat] in Hpn.
    rewrite /uchild /ults_bcs !hmap_hlookup hlookup_hlist_set_ne //
      (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // Hpn //.
  Qed.

  Lemma ofty_rfn_bmask {𝔄} (ty: type 𝔄) (o: option (~~𝔄)) ζm q a n π :
    match o with Some y0 => Some (lty_rfn (OfTy ty) y0 ζm q) | None => None end = Some a →
    prfn_bmask a n π = replicate n None.
  Proof. destruct o; [intros [= <-]; apply prfn_bmask_inl|intros [=]]. Qed.

  Lemma vplace_conv_union_node_drop {UL 𝔄l 𝔄} (K: pctx (unionₛ UL 𝔄l) 𝔄) κx (tyl: typel 𝔄l)
      (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    pctx_uend K = None → lts +!! j = Some (OfTy (tyl +!! j)) → syn_nocell (𝔄l !!ₗ j) →
    vplace_conv K κx (UnionLty UL tyl lts) (UnionLty UL tyl (hlist_set lts j None))
      (λ y y', y' = (y.1, pset y.2 j None)).
  Proof.
    intros Hu Hj Hn. apply vplace_conv_sized.
    { intros _. rewrite !lty_excl_union /ults_excl hcmap_hlist_set list_insert_id //.
      by rewrite hcmap_lookup Hj. }
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. set y := pctx_get K x.
    iDestruct (union_node_drop_ofty_b with "H") as ([Hp Hmk]) "H"; [done|done|].
    set y' : ~~(unionₛ UL 𝔄l) := (y.1, pset y.2 j None).
    have Hp' : upat_p y'.2 = hcmap (λ _ ol, bool_decide (is_Some ol)) (hlist_set lts j None).
    { etrans; [apply (upat_p_pset_none y.2 j)|]. by rewrite Hp hcmap_hlist_set. }
    have Hr := lty_rfn_union tyl lts y ζm (pctx_vpath K). rewrite decide_True // in Hr.
    have Hr' : lty_rfn (UnionLty UL tyl (hlist_set lts j None)) y' ζm (pctx_vpath K) =
        inr (y.1, pset (uentries_rfn lts ζm (pctx_vpath K) y.2) j None).
    { rewrite lty_rfn_union decide_True //. rewrite /y'. cbn [fst snd].
      by rewrite uentries_rfn_hlist_set_none. }
    have Hmj : ∀ a π, uentries_rfn lts ζm (pctx_vpath K) y.2 -!! j = Some a →
        prfn_bmask a (syn_bsize (𝔄l !!ₗ j)) π = replicate (syn_bsize (𝔄l !!ₗ j)) None.
    { intros a π. rewrite uentries_rfn_lookup Hj. apply ofty_rfn_bmask. }
    iModIntro. iExists y', [], 1%Qp, tπh. iSplit; [done|].
    iSplit.
    { iPureIntro. intros ζl. rewrite app_nil_r Hr Hr' !prfn_rsv_union_all.
      intros Hrs k r. destruct (decide (k = j)) as [->|Hne].
      - by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
      - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //. apply Hrs. }
    iSplit.
    { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [done| |].
      - intros n' π. rewrite Hr Hr'. apply prfn_bmask_union_pset_none. intros a. by apply Hmj.
      - by apply hole_rpin_nomarks. }
    iSplitR; [done|]. iIntros "_ !>". rewrite /y'. iFrame.
  Qed.

  Lemma lty_num_receipts_union_drop {UL 𝔄l} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
      (j: fin (length 𝔄l)) (ty: type (𝔄l !!ₗ j)) :
    lts +!! j = Some (OfTy ty) →
    lty_num_receipts (UnionLty UL tyl (hlist_set lts j None)) = lty_num_receipts (UnionLty UL tyl lts).
  Proof.
    intros Hj. apply functional_extensionality=> e. apply functional_extensionality=> mm.
    cbn [lty_num_receipts]. clear tyl.
    induction lts as [|𝔄 𝔄l ol lts IH] in j, ty, Hj |- *; [inv_fin j|].
    revert ty Hj. inv_fin j; simpl; [by intros ty ->|]. intros j ty Hj. by rewrite (IH j ty).
  Qed.

  Lemma lty_pat_union_drop {UL 𝔄l} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
      (j: fin (length 𝔄l)) (ty: type (𝔄l !!ₗ j)) :
    lts +!! j = Some (OfTy ty) →
    lty_pat (UnionLty UL tyl (hlist_set lts j None)) = lty_pat (UnionLty UL tyl lts).
  Proof. intros Hj. cbn [lty_pat]. rewrite hcmap_hlist_set list_insert_id // hcmap_lookup Hj //. Qed.

  Lemma lty_wfg_union_drop s {UL 𝔄l} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) j :
    lty_wfg s (UnionLty UL tyl lts) → lty_wfg s (UnionLty UL tyl (hlist_set lts j None)).
  Proof.
    intros (H1 & H2 & H3 & H4). split_and!; [done|done|done|].
    rewrite -(hlist_set_hlookup lts j) in H4. revert H4. by apply foldr_and_hlist_set.
  Qed.

  (** (I) at a node: the valid field [j] of an unfolded union with any other fields, an
      unblocked leaf of its type with no cells, is invalidated (its entry becomes [None]; the
      bytes stay, its ghost ownership is leaked), outside the whole referent of a unique
      borrow. *)
  Lemma type_union_invalidate_node_vplace_instr {UL 𝔄l 𝔄} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l)
      (j: fin (length 𝔄l)) :
    pctx_uend K = None → lts +!! j = Some (OfTy (tyl +!! j)) → NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl lts)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (hlist_set lts j None))])
      (λ post '-[x], post -[(pctx_set K x.1 ((pctx_get K x.1).1, pset (pctx_get K x.1).2 j None), x.2)]).
  Proof.
    intros Hu Hj Hn Alv. apply typed_instr_of_ghost2.
    have Hf : lty_fold (UnionLty UL tyl (hlist_set lts j None)) = lty_fold (UnionLty UL tyl lts).
    { cbn [lty_fold]. rewrite hmap_hlist_set uftys_hlist_set_none.
      rewrite -{2}(hlist_set_hlookup (hmap _ lts) j) hmap_hlookup Hj uftys_hlist_set //. }
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre _ _ _ K static _ _ (λ _, True)
      (λ y y', y' = (y.1, pset y.2 j None)))].
    - intros post [[x₀ ζm] []] mask π Hπ. split; [done|].
      intros [x₀' ζm'] Hζ Hin (y' & -> & Hx). simpl in *. by subst.
    - by apply lctx_lft_alive_static_r.
    - done.
    - done.
    - by apply lty_num_receipts_le_of_eq, (lty_num_receipts_union_drop _ _ _ (tyl +!! j)).
    - apply lty_blk_ok_same; rewrite (lty_pat_union_drop _ _ _ (tyl +!! j)) //.
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s. apply lty_wfg_union_drop.
    - intros ?? ->. apply syn_pmeta_eq_sized.
    - destruct (vplace_conv_union_node_drop K static tyl lts j Hu Hj) as [Hx Hc]; [done|].
      split; [done|]. iIntros (x ζm dh gh D tid lh tπh bkh G E' _). by apply Hc.
  Qed.

  Lemma type_union_invalidate_node_oplace_instr {UL 𝔄l 𝔄} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔄l) (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) (j: fin (length 𝔄l)) :
    pctx_uend K = None → lts +!! j = Some (OfTy (tyl +!! j)) → NoCell (𝔄l !!ₗ j) →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl lts)] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (hlist_set lts j None))])
      (λ post '-[x], post -[((x.1.1, pctx_set K x.1.2 ((pctx_get K x.1.2).1,
        pset (pctx_get K x.1.2).2 j None)), x.2)]).
  Proof. intros. by apply (type_union_invalidate_node_vplace_instr _ _ _ _ (POwn n K)). Qed.

End union_rules.

(** * Writing a field of a union leaf *)

Section union_write.
  Context `{!typeG Σ}.

  (** Writing field [i] of the leaf [OfTy (union_ty UL tyl)] at the hole of [K] (below any
      number of unique borrows, in both modes of the hole; below no union field with valid
      siblings, [PctxUExcl K]): a typed store of the field at its offset. The old entries are
      leaked (the valid entries other than [i] must be cell-free; the cells of an old entry [i]
      are moved out); entry [i] becomes the written value and the others [None], at any chunks
      that represent it. The union value has a MiniRust value if the field's type has no cells.
      The leaf keeps its type. *)
  Lemma type_write_union_field_instr {UL 𝔄l 𝔄} E L I p pb (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) i :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl)); pb ◁ᵥ (tyl +!! i)]
      ((pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))%E <-{(ty_mty (tyl +!! i))} pb)
      (λ _, +[p ◁ₗ pctx_plug K (OfTy (union_ty UL tyl))])
      (λ post '-[x; b], λ mask π, uothers_nocell (UL:=UL) i (pctx_get K x.1) ∧ ∀ fb, syn_fbytes_ok b fb →
        (syn_nocell (𝔄l !!ₗ i) →
          is_Some (syn_val ((union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)) : ~~(unionₛ UL 𝔄l)))) →
        post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)))
          (union_offset UL 𝔄l i) fb, x.2)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [x [b []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & Tb & _) Obs".
    destruct x as [x₀ ζm]. rewrite /write.
    iDestruct "Obs" as "#Obs". iMod (proph_obs_sat with "PROPH Obs") as %[π0 [Hoth _]]; [solve_ndisj|].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwfp D) "(#⧖ & ⧗p & Own)".
    iDestruct "Tb" as (vb Hpb wb db fvb [-> Hfvb]) "(Hcb & #⧖b & Gb)".
    have ?: Closed [] pb by eapply eval_path_closed.
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The first step gives credits and cumulative time receipts. *)
    iCombine "⧖ ⧖b" as "⧖m".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖m"); [solve_ndisj|].
    iIntros "⧗". set M := D `max` db.
    iDestruct (cumulative_time_receipt_sep 1 (S M) with "⧗") as "[⧗c ⧗k]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖m") as "[_ £]";
      [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    have HM: D ≤ M by rewrite /M; lia.
    iDestruct (lc_weaken ((3 * D + 5) + 1) with "£") as "[£a £g]"; [rewrite /advance_credits; nia|].
    (* The access to the leaf, and its address. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_vplace_wacc_same _ K (union_ty UL tyl) x₀ ζm D tid p v
      with "LFT PROPH UNIQ Hu H1 £a ⧖ ⧗p Own"); [solve_ndisj|done|done|].
    iIntros (lK dh gh [Hdh Hgh]) "(%B & [%Hin %Hag] & Pt) _ Cl".
    iDestruct (bytes_frz_aligned with "Pt") as %Hal. rewrite ty_align_eq in Hal.
    wp_op. wp_bind pb. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    (* The rest and the plain bytes of the field (the cells of an old entry [i] are moved
       out); the old entries are leaked. *)
    iMod (bytes_frz_union_forget_split _ i (tyl +!! i) with "GC £g Pt")
      as (b1 fp b2 bs -> Hlfp Hlen Hc) "[Rest Hbs]"; [solve_ndisj|done|].
    iAssert ⌜length b1 = union_offset UL 𝔄l i⌝%I as %Hb1.
    { iDestruct "Rest" as "(_ & _ & [%H1 _] & _)". done. }
    iApply wp_fupd.
    iApply (wp_val_cells_store_frz with "[$Hbs $Hcb]");
      [solve_lazyE|rewrite ty_align_eq; by apply thin_ptr_aligned_union_field|done|
       by rewrite Hlen ty_bsize_eq|].
    iIntros "!> %fb [Hbs _]".
    iDestruct (bytes_frz_syn_fbytes_ok with "Hbs") as %Hfb.
    iDestruct (bytes_frz_length with "Hbs") as %Hlfb.
    iDestruct (bytes_frz_union_fold_exact (union_ty UL tyl) i (tyl +!! i) b with "[$Rest $Hbs]")
      as "Pt".
    set cs := union_merge UL 𝔄l (pctx_get K x₀).1 i fb.
    have Hcs : union_fchunks UL 𝔄l ((inr <$> b1) ++ fb ++ (inr <$> b2)) = cs.
    { rewrite /cs Hc. symmetry. apply union_merge_fchunks; [by rewrite length_fmap|].
      by rewrite Hlfp Hlfb. }
    rewrite Hcs.
    iDestruct (bytes_frz_fval with "Pt") as %Hv. rewrite -ty_fval_eq in Hv.
    have {}Hv : syn_nocell (𝔄l !!ₗ i) → is_Some (syn_val ((cs, ponly i (Some b)) : ~~(unionₛ UL 𝔄l))).
    { intros Hn. apply union_val_of_fval; [by apply uall_nocell_ponly|done]. }
    iDestruct (union_ty_own_ponly UL tyl i cs b with "Gb") as "Gb".
    (* Close the place at the new value. *)
    iDestruct (cumulative_time_receipt_mono (pctx_dlev K) with "⧗k") as "⧗k"; [lia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖b") as "#⧖k"; [solve_ndisj|].
    set Dn := D `max` (pctx_dlev K + db).
    iCombine "⧖ ⧖k" as "⧖D".
    rewrite /vplace_wcloser.
    iMod ("Cl" $! (cs, ponly i (Some b)) _ db db Dn with "[%] [] Pt Gb") as "[Own H1]";
      [rewrite /Dn; lia| |].
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    (* The records above the leaf agree with its old bytes. *)
    have -> : pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) 0 ((inr <$> b1) ++ fb ++ (inr <$> b2)) =
        pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) (union_offset UL 𝔄l i) fb.
    { rewrite !pctx_bset_set //. destruct Hag as (_ & Hag & _). rewrite (Hag (union_offset UL 𝔄l i) fb).
      - rewrite -Hb1 -(length_fmap (inr : abyte → fbyte) b1) list_inserts_mid //.
        by rewrite Hlfp Hlfb.
      - rewrite !length_app !length_fmap. lia. }
    iDestruct (vplace_at_own_intro with "Own") as "Own".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) (union_offset UL 𝔄l i) fb, ζm)].
    iFrame "L I".
    iSplitR "Obs". { iSplit; [|done]. iExists _. by iFrame. }
    iApply (proph_obs_impl with "Obs")=> π Hπ. apply (proj2 Hπ); [done|].
    exact Hv.
  Qed.



  (** ** Writing a field of an unfolded union of leaves (W0) *)

  Lemma upat_p_pnone {F: syn_type → Type} (𝔄l: list syn_type) :
    upat_p (pnone (F:=F) 𝔄l) = replicate (length 𝔄l) false.
  Proof. induction 𝔄l as [|𝔄 𝔄l IH]; [done|]. by rewrite /= IH. Qed.

  Lemma upat_p_ponly {F: syn_type → Type} {𝔄l} (i: fin (length 𝔄l)) (a: F (𝔄l !!ₗ i)) :
    upat_p (ponly (F:=F) i (Some a)) = <[fin_to_nat i:=true]> (replicate (length 𝔄l) false).
  Proof.
    induction 𝔄l as [|𝔄 𝔄l IH]; [inv_fin i|]. inv_fin i.
    - intros a. by rewrite /= upat_p_pnone.
    - intros i a. by rewrite /= IH.
  Qed.

  (** A change of the hole of [K] at its byte tree (the value is kept), paid with credits: the
      access to the hole, the conversion at the backend of the hole, and the closer. The
      conversion may establish a fact [Φ]. *)
  Lemma vplace_at_change_hole_gen {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt lt': lty 𝔅) x₀ ζm D tid v E (G: iProp Σ) (Φ: Prop) :
    Timeless G → lazyE ⊆ E →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → pat_blk_lfts (lty_pat lt') = [] →
    lty_wf_to (pctx_pos K) lt lt' → hole_xok K lt lt' →
    (∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) ζl →
      prfn_rsv (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) ζl) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    (∀ (G': iProp Σ) tπh bkh dh gh, ⌜Timeless G'⌝ -∗ bk_wf bkh -∗ pctx_uincl K lt -∗ (G' &&{↑NllftG}&&> G) -∗ G' -∗
      hole_bown bkh false false (pctx_hinv K false) lt (pctx_kind K (Owned 0) x₀) (lty_pat lt)
        (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) tπh dh gh tid (pctx_vloc K (lty_size lt) x₀) ={E}=∗
      ⌜Φ⌝ ∗ ∃ tπh', ⌜hole_ok K (pctx_kind K (Owned 0) x₀) None (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        hole_bown bkh false false (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x₀) (lty_pat lt')
          (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) tπh' dh gh tid (pctx_vloc K (lty_size lt) x₀) ∗
        G') -∗
    vplace_at (pctx_plug K lt) (x₀, ζm) D tid v ={E}=∗
      ⌜Φ⌝ ∗ vplace_at (pctx_plug K lt') (x₀, ζm) D tid v ∗ G.
  Proof.
    iIntros (? HE Hf Hsz Hnrc Hp Hto Hxo Hrsv) "#LFT #PROPH #UNIQ #Gk G £ Conv P".
    iDestruct (vplace_at_plug with "P") as (Hwf) "(#⧖ & ⧗p & Own)".
    have Hs : lty_hok K lt' by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Gk G £ Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)";
      [solve_hnsl|done|done|by apply prfn_pmeta_syn_sized|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite hole_bown_unfat //) in "H".
    iMod ("Conv" with "[//] Wf UI G'G G' H") as (HΦ tπh' Hok) "[H G']".
    iMod ("Cl" $! lt' (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D [] 1%Qp True%I None tπh'
      with "[//] [//] [//] [%] [%] [%] [//] [%] [//] [//] [] [] ⧖ G' P [] [H]") as "(Own & G & _)".
    { intros ζl Hr. rewrite app_nil_r. by apply Hrsv. }
    { by apply prfn_pmeta_eq_sized. }
    { apply lty_rok_rfn. }
    { lia. }
    { by iApply prfn_sem_sized. }
    { iRight. iApply pat_mix_of_ok. by iApply big_sepL_pat_ok_nil. }
    { done. }
    { iIntros "_ !>". rewrite hole_bown_unfat //. by iFrame. }
    iModIntro. iFrame "G". iSplit; [done|]. iApply vplace_at_plug.
    iSplit; [iPureIntro; by apply (lty_wf_plug_to K lt lt' Hto Hf Hwf)|].
    iFrame "⧖ Own". iApply (cumulative_time_receipt_mono _ (lty_vnrc (pctx_plug K lt)) with "[$]").
    by apply lty_vnrc_plug_le.
  Qed.

  Lemma vplace_at_change_hole {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lt lt': lty 𝔅) x₀ ζm D tid v E (G: iProp Σ) :
    Timeless G → lazyE ⊆ E →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → pat_blk_lfts (lty_pat lt') = [] →
    lty_wf_to (pctx_pos K) lt lt' → hole_xok K lt lt' →
    (∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) ζl →
      prfn_rsv (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) ζl) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[pctx_lft K]) -∗ G -∗
    £(pctx_vacc_cred K D) -∗
    (∀ (G': iProp Σ) tπh bkh dh gh, ⌜Timeless G'⌝ -∗ bk_wf bkh -∗ pctx_uincl K lt -∗ (G' &&{↑NllftG}&&> G) -∗ G' -∗
      hole_bown bkh false false (pctx_hinv K false) lt (pctx_kind K (Owned 0) x₀) (lty_pat lt)
        (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) tπh dh gh tid (pctx_vloc K (lty_size lt) x₀) ={E}=∗
      ∃ tπh', ⌜hole_ok K (pctx_kind K (Owned 0) x₀) None (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K))
          (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        hole_bown bkh false false (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x₀) (lty_pat lt')
          (lty_rfn lt' (pctx_get K x₀) ζm (pctx_vpath K)) tπh' dh gh tid (pctx_vloc K (lty_size lt) x₀) ∗
        G') -∗
    vplace_at (pctx_plug K lt) (x₀, ζm) D tid v ={E}=∗ vplace_at (pctx_plug K lt') (x₀, ζm) D tid v ∗ G.
  Proof.
    iIntros (?????????) "#LFT #PROPH #UNIQ #Gk G £ Conv P".
    iMod (vplace_at_change_hole_gen K lt lt' x₀ ζm D tid v E G True
      with "LFT PROPH UNIQ Gk G £ [Conv] P") as "(_ & $ & $)"; try done.
    all: try (iIntros (G' tπh bkh dh gh ?) "Wf UI G'G G' H";
      iMod ("Conv" with "[//] Wf UI G'G G' H") as "H"; by iFrame).
    all: try by iModIntro.
  Qed.

  Lemma uapart_only UL 𝔄l (i: fin (length 𝔄l)) :
    uapart UL 𝔄l (<[fin_to_nat i:=true]> (replicate (length 𝔄l) false)).
  Proof.
    apply (uapart_one _ _ _ i)=> j. destruct (decide (j = i)) as [->|Hne]; [done|].
    rewrite list_lookup_insert_ne; [|by intros ?%fin_to_nat_inj].
    intros H. apply lookup_replicate in H as [[=] _].
  Qed.

  (** (W0): writing field [i] of an unfolded union of leaves [UnionLty UL tyl (uleaves tyl
      vm)] at the hole of [K] (in both modes of the hole, below no union field with valid
      siblings): a typed store of the field at its offset; the union becomes the leaf of field
      [i] only, at the value of the write ([type_write_union_field_instr]; the old entries are
      leaked). *)
  Lemma type_write_union_empty_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p pb (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) vm i :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm)); pb ◁ᵥ (tyl +!! i)]
      ((pctx_vexpr K p +ₗ #(union_offset UL 𝔄l i))%E <-{(ty_mty (tyl +!! i))} pb)
      (λ _, +[p ◁ₗ pctx_plug K (UnionLty UL tyl
        (uleaves tyl (<[fin_to_nat i:=true]> (replicate (length 𝔄l) false))))])
      (λ post '-[x; b], λ mask π, uothers_nocell (UL:=UL) i (pctx_get K x.1) ∧ ∀ fb, syn_fbytes_ok b fb →
        (syn_nocell (𝔄l !!ₗ i) →
          is_Some (syn_val ((union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)) : ~~(unionₛ UL 𝔄l)))) →
        post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 i fb, ponly i (Some b)))
          (union_offset UL 𝔄l i) fb, x.2)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [x [b []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & Tb & _) Obs".
    destruct x as [x₀ ζm]. rewrite /write.
    set lt := UnionLty UL tyl (uleaves tyl vm).
    set vm' := <[fin_to_nat i:=true]> (replicate (length 𝔄l) false).
    set lt' := UnionLty UL tyl (uleaves tyl vm').
    set T := union_ty UL tyl.
    iDestruct "Obs" as "#Obs". iMod (proph_obs_sat with "PROPH Obs") as %[π0 [Hoth _]]; [solve_ndisj|].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwfp D) "(#⧖ & ⧗p & Own)".
    iDestruct "Tb" as (vb Hpb wb db fvb [-> Hfvb]) "(Hcb & #⧖b & Gb)".
    have ?: Closed [] pb by eapply eval_path_closed.
    iDestruct (lctx_lft_alive_static_r _ _ _ Alv with "LCNT L E") as "#Alv".
    (* The first step gives credits and cumulative time receipts. *)
    iCombine "⧖ ⧖b" as "⧖m".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖m"); [solve_ndisj|].
    iIntros "⧗". set M := D `max` db.
    iDestruct (cumulative_time_receipt_sep 1 (S M) with "⧗") as "[⧗c ⧗k]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖m") as "[_ £]";
      [solve_ndisj|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    have HfT : lty_fold lt = T by apply lty_fold_union_leaves.
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ static])%I as "#Hα".
    { iApply (guards_transitive with "Ghalf"). iApply "Alv". }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hα"). iApply llftl_intersect_incl_l. }
    have HM: D ≤ M by rewrite /M; lia.
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + (3 * D + 5) + 2 * M + 1) with "£")
      as "[[[[£f £f1] £a] £u] £g]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    (* The union of leaves is folded into its leaf. *)
    iDestruct (vplace_at_close K lt with "⧖ ⧗p Own") as "P"; [done|].
    iMod (vplace_at_change_hole K lt (OfTy T) x₀ ζm D tid v _ (fractional.half γh)
      with "LFT PROPH UNIQ [] H1 £f [£f1] P") as "[P H1]";
      [solve_ndisj|by rewrite HfT|done|apply lty_num_receipts_le_of_eq; symmetry; apply lty_num_receipts_union_uofty|done|
       apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       first [apply hole_xok_of_eq; by rewrite /lt /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /lt /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]|intros ??; apply prfn_rsv_in| | |].
    { iApply (guards_transitive with "Hα"). iApply llftl_intersect_incl_l. }
    { iIntros (G' tπh bkh dh gh ?) "#Wf #UI #G'G G' H".
      iMod (hole_union_fold K static tyl (usel tyl vm) x₀ ζm with "LFT PROPH UNIQ Wf [] G' £f1 H")
        as (_ tπh' Hok) "[H G']"; [solve_ndisj| |].
      { iApply (guards_transitive with "G'G"). by iApply (guards_ulft_uincl with "UI Hα"). }
      iModIntro. iExists tπh'. rewrite uftys_usel. by iFrame. }
    iDestruct (vplace_at_plug with "P") as (Hwfp') "(_ & ⧗p & Own)".
    (* The access to the leaf, and its address. *)
    wp_bind (pctx_vexpr K p).
    iApply (wp_vplace_wacc_same _ K T x₀ ζm D tid p v
      with "LFT PROPH UNIQ Hu H1 £a ⧖ ⧗p Own"); [solve_ndisj|done|done|].
    iIntros (lK dh gh [Hdh Hgh]) "(%B & [%Hin %Hag] & Pt) _ Cl".
    iDestruct (bytes_frz_aligned with "Pt") as %Hal. rewrite ty_align_eq in Hal.
    wp_op. wp_bind pb. iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->".
    (* The rest and the plain bytes of the field (the cells of an old entry [i] are moved
       out); the old entries are leaked. *)
    iMod (bytes_frz_union_forget_split _ i (tyl +!! i) with "GC £g Pt")
      as (b1 fp b2 bs -> Hlfp Hlen Hc) "[Rest Hbs]"; [solve_ndisj|done|].
    iAssert ⌜length b1 = union_offset UL 𝔄l i⌝%I as %Hb1.
    { iDestruct "Rest" as "(_ & _ & [%H1 _] & _)". done. }
    iApply wp_fupd.
    iApply (wp_val_cells_store_frz with "[$Hbs $Hcb]");
      [solve_lazyE|rewrite ty_align_eq; by apply thin_ptr_aligned_union_field|done|
       by rewrite Hlen ty_bsize_eq|].
    iIntros "!> %fb [Hbs _]".
    iDestruct (bytes_frz_syn_fbytes_ok with "Hbs") as %Hfb.
    iDestruct (bytes_frz_length with "Hbs") as %Hlfb.
    iDestruct (bytes_frz_union_fold_exact T i (tyl +!! i) b with "[$Rest $Hbs]") as "Pt".
    set cs := union_merge UL 𝔄l (pctx_get K x₀).1 i fb.
    have Hcs : union_fchunks UL 𝔄l ((inr <$> b1) ++ fb ++ (inr <$> b2)) = cs.
    { rewrite /cs Hc. symmetry. apply union_merge_fchunks; [by rewrite length_fmap|].
      by rewrite Hlfp Hlfb. }
    rewrite Hcs.
    iDestruct (bytes_frz_fval with "Pt") as %Hv. rewrite -ty_fval_eq in Hv.
    have {}Hv : syn_nocell (𝔄l !!ₗ i) → is_Some (syn_val ((cs, ponly i (Some b)) : ~~(unionₛ UL 𝔄l))).
    { intros Hn. apply union_val_of_fval; [by apply uall_nocell_ponly|done]. }
    iDestruct (union_ty_own_ponly UL tyl i cs b with "Gb") as "Gb".
    (* Close the place at the new value. *)
    iDestruct (cumulative_time_receipt_mono (pctx_dlev K) with "⧗k") as "⧗k"; [lia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖b") as "#⧖k"; [solve_ndisj|].
    set Dn := D `max` (pctx_dlev K + db).
    iCombine "⧖ ⧖k" as "⧖D".
    rewrite /vplace_wcloser.
    iMod ("Cl" $! (cs, ponly i (Some b)) _ db db Dn with "[%] [] Pt Gb") as "[Own H1]";
      [rewrite /Dn; lia| |].
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    (* The records above the leaf agree with its old bytes. *)
    have -> : pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) 0 ((inr <$> b1) ++ fb ++ (inr <$> b2)) =
        pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) (union_offset UL 𝔄l i) fb.
    { rewrite !pctx_bset_set //. destruct Hag as (_ & Hag & _). rewrite (Hag (union_offset UL 𝔄l i) fb).
      - rewrite -Hb1 -(length_fmap (inr : abyte → fbyte) b1) list_inserts_mid //.
        by rewrite Hlfp Hlfb.
      - rewrite !length_app !length_fmap. lia. }
    set x' := pctx_bset K (pctx_set K x₀ (cs, ponly i (Some b))) (union_offset UL 𝔄l i) fb.
    (* The leaf is unfolded into the union of the leaf of field [i]. *)
    have Hy' : pctx_get K x' = (cs, ponly i (Some b)) by rewrite /x' pctx_get_bset pctx_get_set.
    have Hp' : upat_p (pctx_get K x').2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm').
    { rewrite Hy' /= upat_p_ponly hcmap_usel // /vm' length_insert length_replicate //. }
    iDestruct (lc_weaken (pctx_vacc_cred K Dn) with "£u") as "£u";
      [have := pctx_vacc_cred_le K Dn; rewrite /Dn /M; lia|].
    iMod (vplace_at_change_hole K (OfTy T) lt' x' ζm Dn tid v _ (fractional.half γh)
      with "LFT PROPH UNIQ Hu H1 £u [] Own") as "[Own H1]";
      [solve_ndisj|by rewrite lty_fold_union_leaves|done|apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty|
       apply pat_blk_union_uofty| |first [apply hole_xok_of_eq; by rewrite /lt' /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /lt' /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]| | |].
    { intros H. apply (lty_wfg_unfold_union _ T); [by apply TCForall_Forall|apply uofty_ileaf|done]. }
    { intros ζl _. rewrite /lt' /uleaves (lty_rfn_union_uofty _ _ _ _ _ Hp'). apply prfn_rsv_uin. }
    { iIntros (G' tπh bkh dh' gh' ?) "#Wf #UI #G'G G' H".
      iMod (hole_union_unfold K tyl vm' x' ζm with "LFT PROPH UNIQ Wf [] G' H") as (Hok) "[H G']";
        [done|rewrite hcmap_usel; [apply uapart_only|by rewrite /vm' length_insert length_replicate]|
         solve_ndisj| |].
      { iApply (guards_transitive with "G'G Hu"). }
      iModIntro. iExists tπh. by iFrame. }
    iDestruct (vplace_at_own_intro with "Own") as "Own".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(x', ζm)].
    iFrame "L I".
    iSplitR "Obs". { iSplit; [|done]. iExists _. by iFrame. }
    iApply (proph_obs_impl with "Obs")=> π Hπ. apply (proj2 Hπ); [done|].
    exact Hv.
  Qed.

  (** (I-c): the field [j] of an unfolded union of leaves [UnionLty UL tyl (uleaves tyl vm)],
      whose type may have cells, is invalidated, with the premises and the spec of (IL-c)
      ([type_union_invalidate_leaf_cell_vplace_instr]); the union becomes the union of the
      leaves at [<[j:=false]> vm]. It folds the union, invalidates the field of the leaf and
      unfolds it, in one instruction. *)
  Lemma type_union_invalidate_cell_vplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K} (tyl: typel 𝔄l) (vm: list bool)
      (j: fin (length 𝔄l)) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl vm))] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
      (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get K x.1) fb →
        post -[(pctx_bset K (pctx_set K x.1 (union_merge UL 𝔄l (pctx_get K x.1).1 j fb,
          pset (pctx_get K x.1).2 j None)) (union_offset UL 𝔄l j) fb, x.2)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [x []]) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [Tp _] Obs".
    destruct x as [x₀ ζm].
    set lt := UnionLty UL tyl (uleaves tyl vm).
    set vm' := <[fin_to_nat j:=false]> vm.
    set lt' := UnionLty UL tyl (uleaves tyl vm').
    set T := union_ty UL tyl.
    have HfT : lty_fold lt = T by apply lty_fold_union_leaves.
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwfp D) "(#⧖ & ⧗p & Own)".
    iDestruct (lctx_lft_alive_static_r _ _ _ Alv with "LCNT L E") as "#Alv".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|]. iIntros "£ _".
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ static])%I as "#Hα".
    { iApply (guards_transitive with "Ghalf"). iApply "Alv". }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hα"). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + (3 * D + 5) + 1 + pctx_vacc_cred K D)
      with "£") as "[[[[£f £f1] £a] £g] £u]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    (* The union of leaves is folded into its leaf. *)
    iDestruct (vplace_at_close K lt with "⧖ ⧗p Own") as "P"; [done|].
    iMod (vplace_at_change_hole_gen K lt (OfTy T) x₀ ζm D tid v _ (fractional.half γh)
      (upat_p (pctx_get K x₀).2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm) ∧
        uapart UL 𝔄l (hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm)))
      with "LFT PROPH UNIQ [] H1 £f [£f1] P") as ([Hpat Hap]) "[P H1]";
      [solve_ndisj|by rewrite HfT|done|apply lty_num_receipts_le_of_eq; symmetry; apply lty_num_receipts_union_uofty|done|
       apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       first [apply hole_xok_of_eq; by rewrite /lt /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /lt /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]|intros ??; apply prfn_rsv_in| | |].
    { iApply (guards_transitive with "Hα"). iApply llftl_intersect_incl_l. }
    { iIntros (G' tπh bkh dh gh ?) "#Wf #UI #G'G G' H".
      iMod (hole_union_fold K static tyl (usel tyl vm) x₀ ζm with "LFT PROPH UNIQ Wf [] G' £f1 H")
        as (Hpa tπh' Hok) "[H G']"; [solve_ndisj| |].
      { iApply (guards_transitive with "G'G"). by iApply (guards_ulft_uincl with "UI Hα"). }
      iModIntro. iSplit; [done|]. iExists tπh'. rewrite uftys_usel. by iFrame. }
    iDestruct (vplace_at_plug with "P") as (Hwfp') "(_ & ⧗p & Own)".
    (* The cells of field [j] of the leaf are forgotten. *)
    iMod (vplace_leaf_acc K T x₀ ζm D tid v _ (fractional.half γh)
      with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh bss) "(% & G' & -> & (%Hdh & %Hgh & %Hin) & _ & (%B & %Hag & Pt) & Gho & P & Cl)";
      [done|solve_ndisj|].
    iDestruct (bytes_frz_length with "Pt") as %HlB. rewrite syn_bsize_union in HlB.
    iMod (bytes_frz_union_forget_field with "GC £g Pt") as (fb Hfb) "Pt"; [solve_ndisj|].
    set y' : ~~(unionₛ UL 𝔄l) :=
      (union_merge UL 𝔄l (pctx_get K x₀).1 j fb, pset (pctx_get K x₀).2 j None).
    iDestruct (union_ty_own_laterN_drop_at _ _ 0 j (union_merge UL 𝔄l (pctx_get K x₀).1 j fb)
      with "Gho") as "Gho".
    iMod ("Cl" $! y' _ dh gh D with "[%] ⧖ G' P Pt Gho") as "[Own H1]"; [lia|].
    have Hx' : pctx_bset K (pctx_set K x₀ y') 0 (list_inserts (union_offset UL 𝔄l j) fb B) =
        pctx_bset K (pctx_set K x₀ y') (union_offset UL 𝔄l j) fb.
    { rewrite !pctx_bset_set //. destruct Hag as (_ & Hag & _). rewrite (Hag (union_offset UL 𝔄l j) fb) //.
      destruct Hfb as [Hlfb _]. have := union_offset_bound UL 𝔄l j. rewrite Hlfb HlB. lia. }
    iDestruct (vplace_at_close K _ (pctx_bset K (pctx_set K x₀ y') 0
      (list_inserts (union_offset UL 𝔄l j) fb B)) _ D with "⧖ ⧗p [Own]") as "Own"; [done| |].
    { rewrite pctx_get_bset pctx_get_set // pctx_bset_set // pctx_vrfn_set //. by apply pctx_in_bset. }
    rewrite Hx'.
    set x' := pctx_bset K (pctx_set K x₀ y') (union_offset UL 𝔄l j) fb.
    (* The leaf is unfolded into the union of the leaves at [vm']. *)
    have Hy' : pctx_get K x' = y' by rewrite /x' pctx_get_bset pctx_get_set.
    have Hp' : upat_p (pctx_get K x').2 = hcmap (λ _ o, bool_decide (is_Some o)) (usel tyl vm').
    { rewrite Hy' /= upat_p_pset_none Hpat /vm' hcmap_usel_insert_false //. }
    iMod (vplace_at_change_hole K (OfTy T) lt' x' ζm D tid _ _ (fractional.half γh)
      with "LFT PROPH UNIQ Hu H1 £u [] Own") as "[Own H1]";
      [solve_ndisj|by rewrite lty_fold_union_leaves|done|apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty|
       apply pat_blk_union_uofty| |first [apply hole_xok_of_eq; by rewrite /lt' /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty | intros _; by rewrite /lt' /uleaves ?lty_excl_union_uofty ?lty_xexcl_union_uofty]| | |].
    { intros Hw. apply (lty_wfg_unfold_union _ T); [by apply TCForall_Forall|apply uofty_ileaf|done]. }
    { intros ζl _. rewrite /lt' /uleaves (lty_rfn_union_uofty _ _ _ _ _ Hp'). apply prfn_rsv_uin. }
    { iIntros (G'' tπh bkh dh' gh' ?) "#Wf #UI #G'G G' H".
      iMod (hole_union_unfold K tyl vm' x' ζm with "LFT PROPH UNIQ Wf [] G' H") as (Hok) "[H G']";
        [done|rewrite /vm' hcmap_usel_insert_false; by apply uapart_insert_false|solve_ndisj| |].
      { iApply (guards_transitive with "G'G Hu"). }
      iModIntro. iExists tπh. by iFrame. }
    iDestruct (vplace_at_own_intro with "Own") as "Own".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    wp_seq. wp_seq. wp_seq.
    iExists -[(x', ζm)]. iFrame "L I". iSplitR "Obs". { iSplit; [|done]. iExists _. by iFrame. }
    iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ.
  Qed.

  Lemma type_union_invalidate_cell_oplace_instr {UL 𝔄l 𝔄} `{!TCForall Sized 𝔄l} E L I p n (K: pctx (unionₛ UL 𝔄l) 𝔄)
      `{!PctxNoShr K} `{!PctxUExcl K} (tyl: typel 𝔄l) (vm: list bool) (j: fin (length 𝔄l)) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uleaves tyl vm))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (UnionLty UL tyl (uleaves tyl (<[fin_to_nat j:=false]> vm)))])
      (λ post '-[x], λ mask π, ∀ fb, ufield_forget j (pctx_get (POwn n K) x.1) fb →
        post -[(pctx_bset (POwn n K) (pctx_set (POwn n K) x.1
          (union_merge UL 𝔄l (pctx_get (POwn n K) x.1).1 j fb, pset (pctx_get (POwn n K) x.1).2 j None))
          (union_offset UL 𝔄l j) fb, x.2)] mask π).
  Proof.
    intros. have ? : PctxUExcl (POwn n K) by exact PctxUExcl0.
    by apply (type_union_invalidate_cell_vplace_instr _ _ _ _ (POwn n K)).
  Qed.
End union_write.

(** * The shared view of a union *)

Section union_shr.
  Context `{!typeG Σ}.

  (** At the root (a shared reference value): the view of the referent is unfolded at fields
      [vm] that are valid (a spec precondition; the fields not in [vm] may be valid or not; the
      referent does not change). *)
  Lemma tctx_unfold_vplace_shr_union {UL 𝔄l 𝔅} `{!TCForall Sized 𝔄l} E L p κ (K: pctx (unionₛ UL 𝔄l) 𝔅)
      (tyl: typel 𝔄l) (vm: list bool) :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (OfTy (union_ty UL tyl))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (UnionLty UL tyl (uleaves tyl vm))) κ]
      (λ post '-[x], λ mask π, (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true →
        is_Some ((pctx_get K x.1.2).2 -!! j)) ∧ post -[x] mask π).
  Proof.
    eapply tctx_incl_impl; [apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[] -[]
      (λ _, True) (λ y _, ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true → is_Some (y.2 -!! j))
      True)| |].
    - apply lty_fold_union_leaves.
    - apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty.
    - intros _ _ Hw. apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|done].
    - by iIntros.
    - intros _ y _ Hvm _. split; [done|]. by apply lty_vin_union_leaves.
    - by iIntros.
    - intros post [x []] mask π [HP Hpost]. split; [done|]. by intros _.
    - intros post post' Hpost [x []] mask π. simpl. by rewrite Hpost.
  Qed.

  (** Below a root pointer, at the hole of [K]. *)
  Lemma type_unfold_vplace_shr_union_instr {UL 𝔄l 𝔅 𝔄} `{!TCForall Sized 𝔄l} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx (unionₛ UL 𝔄l) 𝔅) (tyl: typel 𝔄l) (vm: list bool) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (OfTy (union_ty UL tyl))) κ)]
      (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (UnionLty UL tyl (uleaves tyl vm))) κ)])
      (λ post '-[x], λ mask π, (∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true →
        is_Some ((pctx_get K2 (pctx_get K x.1).2).2 -!! j)) ∧ post -[x] mask π).
  Proof.
    intros Alv. apply (type_change_vplace_shr_gen_instr E L I p K κ K2 _ _
      (λ y, ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true → is_Some (y.2 -!! j))); [done|apply lty_fold_union_leaves|apply lty_num_receipts_le_of_eq, lty_num_receipts_union_uofty| |].
    - intros H. apply (lty_wfg_unfold_union _ (union_ty UL tyl)); [by apply TCForall_Forall|apply uofty_ileaf|done].
    - intros y _ Hvm. by apply lty_vin_union_leaves.
  Qed.

  (** The view of a union of leaves is folded back. *)
  Lemma tctx_fold_vplace_shr_union {UL 𝔄l 𝔅} E L p κ (K: pctx (unionₛ UL 𝔄l) 𝔅)
      (tyl: typel 𝔄l) (os: hlist (λ 𝔄, option (type 𝔄)) 𝔄l) :
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K (UnionLty UL tyl (uofty os))) κ]
      +[p ◁ₗ ShrLty (pctx_plug K (OfTy (union_ty UL (uftys tyl os)))) κ]
      (λ post '-[x], post -[x]).
  Proof.
    eapply tctx_incl_impl; [apply (tctx_vplace_shr_change_q E L p κ K _ _ +[] +[] -[]
      (λ _, True) (λ _ _, True) True)| |].
    - by rewrite lty_fold_union_uofty.
    - apply lty_num_receipts_le_of_eq. symmetry. apply lty_num_receipts_union_uofty.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_fold_ofty; [by intros []|done].
    - by iIntros.
    - done.
    - by iIntros.
    - intros post [x []] mask π Hpost. split; [done|]. by intros _.
    - intros post post' Hpost [x []] mask π. simpl. by rewrite Hpost.
  Qed.
End union_shr.
