(** * The rest of a place at byte trees

  The lemmas on [pctx_obgownb … r tπh Xh bkh tπ …] (the rest of a place of context [K] at the
  backend of its root, at the byte tree [tπ] of the root, for the hole at the refinement [r],
  the byte tree [tπh], the exclusive bytes [Xh] and the backend [bkh]; [typing/lpath.v]): the
  split of a plugged place into its hole and the rest, the bytes of the hole in those of the
  root, and the change of the hole. *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lpath bytes_layout bytes_exact bown_obs slice_ty union uniq_util bmask_plug.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".
Open Scope nat_scope.



(** * Unfolded unions: facts on the step [PUnionF] *)

Lemma nocelll_lookup 𝔄l (i: fin (length 𝔄l)) : NoCellL 𝔄l → syn_nocell (𝔄l !!ₗ i).
Proof.
  rewrite /NoCellL. intros Hl. induction 𝔄l as [|𝔄 𝔄l IH]; [inv_fin i|].
  move: Hl=> /= /andb_True[H Hl]. inv_fin i; [done|]. intros i. by apply IH.
Qed.

Lemma ucell_go_some n ovs ces k o : ucell_go n ovs = Some ces → ovs !! k = Some (Some o) → is_Some o.
Proof.
  induction ovs as [|oe ovs IH] in n, ces, k |- *; [done|]. intros Hg Hk.
  destruct k as [|k]; simpl in Hk.
  - injection Hk as ->. destruct o as [fv|]; [by eexists|done].
  - cbn [ucell_go] in Hg. destruct oe as [[fv|]|]; [|done|by eapply IH].
    case_decide; [by eapply IH|]. apply fmap_Some in Hg as (ces' & Hg & _). by eapply IH.
Qed.

Lemma pctx_in_region_hasptr `{!typeG Σ} {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_in_region K = negb (pctx_hasptr K).
Proof. induction K; simpl; done. Qed.


(** * Unfolded unions: the chunks, the masks and the byte state of a node

  Pure facts for the field step [PUnionF] of the rest of a place ([union_cnode]). *)

(** The chunks of a union folded over the masks of its entries, as a function of the
    positions of the chunks. *)
Lemma popt_fold_uover {A} {F: A → Type} (mf: ∀ X, F X → list (option fbyte)) chs {Xl: list A}
    offsets (xl: plist (λ X, option (F X)) Xl) rc :
  popt_fold_offset (λ X o a acc, uover chs acc o (mf X a)) offsets xl rc =
    chunks_map chs rc (λ p b, popt_fold_offset (λ X o a b', uf_at o (mf X a) p b') offsets xl b).
Proof.
  induction Xl as [|X Xl IH] in offsets, xl |- *.
  - cbn [popt_fold_offset]. by rewrite chunks_map_id.
  - destruct xl as [o xl]. cbn [popt_fold_offset]. rewrite IH.
    destruct o as [a|]; [|done]. by rewrite uover_chunks_map chunks_map_compose.
Qed.

Lemma prfn_uchunks_map {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) π :
  prfn_uchunks (UL:=UL) rc rs π = chunks_map (union_chs UL 𝔄l) rc (λ p b,
    popt_fold_offset (λ X o r' b', uf_at o (prfn_bmask (𝔄:=X) r' (syn_bsize X) π) p b')
      (union_offsets UL 𝔄l) rs b).
Proof. apply (popt_fold_uover (λ X r', prfn_bmask (𝔄:=X) r' (syn_bsize X) π)). Qed.

(** The entries whose masks are [None] at the position [p] keep the chunks there. *)
Lemma popt_fold_uf_at_none {A} {F: A → Type} (mf: ∀ X, F X → list (option fbyte)) {Xl: list A}
    offsets (xl: plist (λ X, option (F X)) Xl) p b :
  (∀ (j: fin (length Xl)) a, xl -!! j = Some a → nth (fin_to_nat j) offsets 0 ≤ p →
     mjoin (mf _ a !! (p - nth (fin_to_nat j) offsets 0)) = None) →
  popt_fold_offset (λ X o a b', uf_at o (mf X a) p b') offsets xl b = b.
Proof.
  intros H. apply popt_fold_offset_id. intros j a acc Ha. rewrite /uf_at. case_decide as Hp; [|done].
  by rewrite (H j a Ha Hp).
Qed.

(** A fold over the entries of a union with the entry [i] replaced by one that acts in the
    same way. *)
Lemma popt_fold_offset_ext_i {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A} offsets
    (xl: plist (λ X, option (F X)) Xl) i (a a': F (Xl !!ₗ i)) b :
  (∀ o b', f _ o a b' = f _ o a' b') →
  popt_fold_offset f offsets (pset xl i (Some a)) b = popt_fold_offset f offsets (pset xl i (Some a')) b.
Proof.
  intros H. apply popt_fold_offset_ext_l. intros j. destruct (decide (j = i)) as [->|Hj].
  - by rewrite !(pset_lookup (F:=λ X, option (F X))).
  - rewrite !(pset_lookup_ne (F:=λ X, option (F X))) //. by destruct (xl -!! j).
Qed.

Lemma prfn_uchunks_ext_i {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (a a': prfn (𝔄l !!ₗ i)) π :
  prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π →
  prfn_uchunks (UL:=UL) rc (pset rs i (Some a')) π = prfn_uchunks (UL:=UL) rc (pset rs i (Some a)) π.
Proof. intros H. rewrite /prfn_uchunks. apply popt_fold_offset_ext_i. intros o b'. by rewrite H. Qed.

Lemma union_msep_ext_i UL {𝔄l} (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (a a': prfn (𝔄l !!ₗ i)) :
  (∀ π, prfn_bmask a' (syn_bsize (𝔄l !!ₗ i)) π = prfn_bmask a (syn_bsize (𝔄l !!ₗ i)) π) →
  union_msep UL (pset rs i (Some a)) → union_msep UL (pset rs i (Some a')).
Proof.
  intros H Hm j1 j2 rj Hne Hs1 Hj2 π k Hk.
  have Hs1' : is_Some (pset rs i (Some a) -!! j1).
  { destruct (decide (j1 = i)) as [->|Hj1].
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
    - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hs1.
      by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))). }
  destruct (decide (j2 = i)) as [->|Hj].
  - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Hj2. injection Hj2 as <-. rewrite H.
    apply (Hm j1 i a); [done|done| |done]. by rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
  - rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hj2.
    apply (Hm j1 j2 rj); [done|done| |done]. by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
Qed.

(** The chunks of a union whose only valid entry is [i]. *)
Lemma prfn_uchunks_only {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) i (r: prfn (𝔄l !!ₗ i)) π :
  (∀ j, j ≠ i → rs -!! j = None) →
  prfn_uchunks (UL:=UL) rc (pset rs i (Some r)) π =
    uover (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i) (prfn_bmask r (syn_bsize (𝔄l !!ₗ i)) π).
Proof.
  intros Hn. rewrite /prfn_uchunks (popt_fold_offset_only _ _ _ i).
  - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) popt_fold_offset_ponly. done.
  - intros j a acc Hne Ha. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // Hn // in Ha.
Qed.

(** The chunks [fchunks chs T] of bytes [T], as a function of the positions of chunks [rc] of
    the same shape. *)
Lemma fchunks_lookup_map chs rc (T: list fbyte) G :
  fchunks chs T = chunks_map chs rc G →
  ∀ k ch c j b, chs !! k = Some ch → rc !! k = Some c → c !! j = Some b →
    T !! (ch.1 + j) = Some (G (ch.1 + j) b).
Proof.
  intros H k ch c j b Hch Hc Hb.
  have Hk : fchunks chs T !! k = chunks_map chs rc G !! k by rewrite H.
  rewrite /fchunks /chunks_map list_lookup_fmap list_lookup_imap Hch Hc /= in Hk.
  injection Hk as Hk.
  have Hj : list_slice ch.1 ch.2 T !! j = imap (λ j b, G (ch.1 + j) b) c !! j by rewrite Hk.
  rewrite list_lookup_imap Hb /= /list_slice in Hj.
  apply lookup_take_Some in Hj as [Hj _]. by rewrite lookup_drop in Hj.
Qed.

Lemma fchunks_shape chs rc (T: list fbyte) G :
  fchunks chs T = chunks_map chs rc G →
  length rc = length chs ∧
  ∀ k ch c, chs !! k = Some ch → rc !! k = Some c → length c = length (list_slice ch.1 ch.2 T).
Proof.
  intros H. split.
  - have := f_equal length H. by rewrite /fchunks length_fmap length_chunks_map.
  - intros k ch c Hch Hc.
    have Hk : fchunks chs T !! k = chunks_map chs rc G !! k by rewrite H.
    rewrite /fchunks /chunks_map list_lookup_fmap list_lookup_imap Hch Hc /= in Hk.
    injection Hk as Hk. by rewrite Hk length_imap.
Qed.

Lemma fchunks_chunks_map chs rc (T: list fbyte) G :
  length rc = length chs →
  (∀ k ch c, chs !! k = Some ch → rc !! k = Some c → length c = length (list_slice ch.1 ch.2 T)) →
  (∀ k ch c j b, chs !! k = Some ch → rc !! k = Some c → c !! j = Some b →
     T !! (ch.1 + j) = Some (G (ch.1 + j) b)) →
  fchunks chs T = chunks_map chs rc G.
Proof.
  intros Hl Hs Hp. apply list_eq=> k. rewrite /fchunks /chunks_map list_lookup_fmap list_lookup_imap.
  destruct (chs !! k) as [ch|] eqn:Ech; last first.
  { have Hn : rc !! k = None.
    { apply lookup_ge_None_2. apply lookup_ge_None_1 in Ech. lia. }
    by rewrite Hn. }
  destruct (rc !! k) as [c|] eqn:Ec; last first.
  { apply lookup_ge_None_1 in Ec. apply lookup_lt_Some in Ech. lia. }
  simpl. f_equal. apply list_eq=> j. rewrite list_lookup_imap.
  destruct (c !! j) as [b|] eqn:Eb; simpl.
  - have HT := Hp k ch c j b Ech Ec Eb.
    have Hj : j < length c by eapply lookup_lt_Some.
    rewrite (Hs k ch c Ech Ec) /list_slice length_take in Hj.
    rewrite /list_slice lookup_take; [|lia]. by rewrite lookup_drop HT.
  - apply lookup_ge_None. rewrite -(Hs k ch c Ech Ec). by apply lookup_ge_None_1.
Qed.

(** The chunks of the bytes [T] of a union after a write of [fb] at [o + h] (in the field at
    [o], of mask [Mf]). *)
Lemma union_fchunks_write chs rc o h (T: list fbyte) (Mf Mh': list (option fbyte)) fb :
  fchunks chs T = uover chs rc o Mf → length Mh' = length fb → h + length fb ≤ length Mf →
  fchunks chs (list_inserts (o + h) (bover Mh' fb) T) =
    uover chs (union_merge_at chs rc (o + h) fb) o (list_inserts h Mh' Mf).
Proof.
  intros H HMh Hb. rewrite uover_chunks_map in H.
  destruct (fchunks_shape _ _ _ _ H) as [Hl Hs]. have Hp := fchunks_lookup_map _ _ _ _ H.
  rewrite union_merge_at_chunks_map; [|lia]. rewrite uover_chunks_map chunks_map_compose.
  apply fchunks_chunks_map; [done| |].
  - intros k ch c Hch Hc. rewrite (Hs k ch c Hch Hc) /list_slice !length_take !length_drop length_inserts //.
  - intros k ch c j b0 Hch Hc Hb'. have HT := Hp k ch c j b0 Hch Hc Hb'.
    set p := ch.1 + j. fold p in HT |- *.
    have HpT : p < length T by eapply lookup_lt_Some.
    rewrite lookup_inserts_gen length_bover /mf_at /uf_at.
    destruct (decide (o + h ≤ p < o + h + length fb)) as [Hin|Hin].
    + rewrite decide_True //. rewrite lookup_bover. rewrite decide_True; [|lia].
      rewrite lookup_inserts_gen decide_True; [|lia]. rewrite decide_True; [|lia].
      replace (p - o - h) with (p - (o + h)) by lia.
      destruct (lookup_lt_is_Some_2 fb (p - (o + h))) as [b1 Hb1]; [lia|]. rewrite Hb1 /=.
      destruct (Mh' !! (p - (o + h))) as [m|] eqn:Em; [done|apply lookup_ge_None_1 in Em; lia].
    + rewrite HT /uf_at. destruct (decide (o ≤ p)) as [Ho|Ho]; [|done].
      rewrite lookup_inserts_gen decide_False; [done|lia].
Qed.

(** The chunks of the bytes [T] of a union after a change of the hole at [o + h] that keeps its
    bytes but for its new prophetic positions [Mh']. *)
Lemma union_fchunks_keep chs rc o h (T: list fbyte) (Mf Mh Mh': list (option fbyte)) :
  fchunks chs T = uover chs rc o Mf → list_inserts h Mh Mf = Mf → bmask_incl Mh Mh' →
  length Mh' = length Mh → h + length Mh ≤ length Mf →
  fchunks chs (list_inserts (o + h) (bover Mh' (list_slice (o + h) (length Mh) T)) T) =
    uover chs rc o (list_inserts h Mh' Mf).
Proof.
  intros H HMh Hi HlMh Hb. rewrite uover_chunks_map in H.
  destruct (fchunks_shape _ _ _ _ H) as [Hl Hs]. have Hp := fchunks_lookup_map _ _ _ _ H.
  rewrite uover_chunks_map. apply fchunks_chunks_map; [done| |].
  - intros k ch c Hch Hc. rewrite (Hs k ch c Hch Hc) /list_slice !length_take !length_drop length_inserts //.
  - intros k ch c j b Hch Hc Hb'. have HT := Hp k ch c j b Hch Hc Hb'.
    set p := ch.1 + j. fold p in HT |- *.
    have HpT : p < length T by eapply lookup_lt_Some.
    rewrite lookup_inserts_gen length_bover /list_slice length_take length_drop.
    have ? := Nat.le_min_l (length Mh) (length T - (o + h)).
    have ? := Nat.le_min_r (length Mh) (length T - (o + h)).
    destruct (decide (o + h ≤ p < o + h + length Mh `min` (length T - (o + h)))) as [Hin|Hin].
    + rewrite decide_True //. rewrite lookup_bover lookup_take; [|lia]. rewrite lookup_drop.
      replace (o + h + (p - (o + h))) with p by lia. rewrite HT /=.
      rewrite /uf_at. repeat (rewrite (decide_True (P:=o ≤ p)); [|lia]).
      rewrite lookup_inserts_gen (decide_True (P:=h ≤ p - o < h + length Mh')); [|lia].
      rewrite (decide_True (P:=p - o < length Mf)); [|lia].
      replace (p - o - h) with (p - (o + h)) by lia.
      destruct (Mh' !! (p - (o + h))) as [[b'|]|] eqn:Em; simpl; [done| |].
      * move: HT. rewrite /uf_at decide_True; [|lia].
        have EM : Mf !! (p - o) = Mh !! (p - (o + h)).
        { rewrite -HMh lookup_inserts_gen decide_True; [|lia]. rewrite decide_True; [|lia].
          f_equal. lia. }
        rewrite EM. destruct (Mh !! (p - (o + h))) as [[b''|]|] eqn:E; simpl; [|done|done].
        destruct (Hi _ _ E) as [? E2]. by rewrite Em in E2.
      * apply lookup_ge_None_1 in Em. lia.
    + rewrite HT /uf_at. destruct (decide (o ≤ p)) as [Ho|Ho]; [|done].
      rewrite lookup_inserts_gen decide_False; [done|lia].
Qed.

(** The chunks [rc] of a union of bytes [T] (as a function [G] of the positions) already
    hold the bytes [B] at [P] if [G] keeps the chunks there. *)
Lemma union_merge_at_self chs rc (T: list fbyte) G P (B: list fbyte) :
  fchunks chs T = chunks_map chs rc G →
  (∀ p b, P ≤ p < P + length B → G p b = b) →
  (∀ p, P ≤ p < P + length B → p < length T → T !! p = B !! (p - P)) →
  union_merge_at chs rc P B = rc.
Proof.
  intros H HG HT. destruct (fchunks_shape _ _ _ _ H) as [Hl _]. have Hp := fchunks_lookup_map _ _ _ _ H.
  rewrite union_merge_at_chunks_map; [|lia]. rewrite -{2}(chunks_map_id chs rc).
  apply chunks_map_ext. intros k ch c j b Hch Hc Hb. have HTp := Hp k ch c j b Hch Hc Hb.
  rewrite /mf_at. case_decide as Hin; [|done].
  have HpT : ch.1 + j < length T by eapply lookup_lt_Some; exact HTp.
  rewrite HG in HTp; [|lia]. rewrite HT in HTp; [|lia|done]. by rewrite HTp.
Qed.

(** The bytes of the field [j] of a union at the bytes [T]. *)
Lemma fslice_lookup o 𝔅 (T: list fbyte) k :
  k < syn_bsize 𝔅 → fslice o 𝔅 T !! k = T !! (o + k).
Proof. intros Hk. rewrite /fslice /list_slice lookup_take // lookup_drop //. Qed.

Lemma list_inserts_slice_self {A} o n (T: list A) : list_inserts o (list_slice o n T) T = T.
Proof.
  apply list_eq=> p. rewrite lookup_inserts_gen /list_slice length_take length_drop.
  have ? := Nat.le_min_l n (length T - o). have ? := Nat.le_min_r n (length T - o).
  case_decide; [|done]. case_decide; [|symmetry; apply lookup_ge_None_2; lia].
  rewrite lookup_take; [|lia]. rewrite lookup_drop. f_equal. lia.
Qed.

Lemma list_inserts_none_nones o n m :
  list_inserts o (replicate n (@None fbyte)) (replicate m None) = replicate m None.
Proof.
  apply list_eq=> p. rewrite lookup_inserts_gen !length_replicate.
  case_decide; [|done]. case_decide.
  - rewrite !lookup_replicate_2 //; lia.
  - symmetry. apply lookup_ge_None_2. rewrite length_replicate. lia.
Qed.

(** The first valid field ([vm]) of a union whose range contains the byte [k]. *)
Definition ufirst (UL: union_layout) (𝔅l: syn_typel) (vm: list bool) (k: nat) : option (fin (length 𝔅l)) :=
  head (filter (λ j: fin (length 𝔅l), vm !! fin_to_nat j = Some true ∧
    union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j)) (fin_enum (length 𝔅l))).

Lemma ufirst_Some UL 𝔅l vm k j :
  ufirst UL 𝔅l vm k = Some j →
  vm !! fin_to_nat j = Some true ∧ union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j).
Proof. rewrite /ufirst. intros Hj%head_Some_elem_of. by apply elem_of_list_filter in Hj as [? _]. Qed.

Lemma ufirst_None UL 𝔅l vm k : ufirst UL 𝔅l vm k = None → ufree UL 𝔅l vm k.
Proof.
  rewrite /ufirst. intros Hn%head_None j Hj Hr. have Hin : j ∈ filter (λ j: fin (length 𝔅l),
    vm !! fin_to_nat j = Some true ∧ union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))
    (fin_enum (length 𝔅l)).
  { apply elem_of_list_filter. split; [done|]. apply elem_of_fin_enum. }
  rewrite Hn in Hin. by apply elem_of_nil in Hin.
Qed.

(** The bytes of a union built from the bytes [fbs] of its storage and the bytes [f j] of its
    valid fields [vm] ([union_tpin]). *)
Definition union_tbuild (UL: union_layout) (𝔅l: syn_typel) (fbs: list fbyte) (vm: list bool)
    (f: fin (length 𝔅l) → list fbyte) : list fbyte :=
  imap (λ k b, match ufirst UL 𝔅l vm k with
    | Some j => default b (f j !! (k - union_offset UL 𝔅l j)) | None => b end) fbs.

Lemma union_tbuild_ext UL 𝔅l fbs vm (f f': fin (length 𝔅l) → list fbyte) :
  (∀ j, vm !! fin_to_nat j = Some true → f j = f' j) →
  union_tbuild UL 𝔅l fbs vm f = union_tbuild UL 𝔅l fbs vm f'.
Proof.
  intros H. apply imap_ext=> k b _. destruct (ufirst UL 𝔅l vm k) as [j|] eqn:Ej; [|done].
  destruct (ufirst_Some _ _ _ _ _ Ej) as [Hv _]. by rewrite H.
Qed.

Lemma union_tbuild_agree UL 𝔅l fbs vm (f: fin (length 𝔅l) → list fbyte) (T: list fbyte) :
  length T = length fbs →
  (∀ (j: fin (length 𝔅l)) k, vm !! fin_to_nat j = Some true →
     union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j) → k < length T →
     f j !! (k - union_offset UL 𝔅l j) = T !! k) →
  (∀ k, ufree UL 𝔅l vm k → T !! k = fbs !! k) →
  union_tbuild UL 𝔅l fbs vm f = T.
Proof.
  intros Hl Hf Hfr. apply list_eq=> k. rewrite /union_tbuild list_lookup_imap.
  destruct (fbs !! k) as [b|] eqn:Eb; simpl; last first.
  { symmetry. apply lookup_ge_None. apply lookup_ge_None in Eb. lia. }
  have HkT : k < length T by apply lookup_lt_Some in Eb; lia.
  destruct (ufirst UL 𝔅l vm k) as [j|] eqn:Ej.
  - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hv Hr]. rewrite Hf //.
    destruct (lookup_lt_is_Some_2 T k) as [t ->]; done.
  - rewrite Hfr; [done|by apply ufirst_None].
Qed.

(** The byte state of a union built from the byte states [tπs] of its valid fields depends
    only on them. *)
Lemma union_tbuild_tdep UL 𝔅l fbs vm (tπs: fin (length 𝔅l) → proph btree) :
  union_tdep 𝔅l vm tπs (λ π, bt_leaf (union_tbuild UL 𝔅l fbs vm (λ j, bt_bytes (tπs j π)))).
Proof.
  intros ζl Hd π π' Hπ. f_equal. apply union_tbuild_ext=> j Hj. by rewrite (Hd j Hj π π' Hπ).
Qed.

(** The pins of a union at the bytes [T] built from its valid fields. *)
Lemma union_tpin_tbuild UL 𝔅l fbs vm (tπs: fin (length 𝔅l) → proph btree) (Tπ: proph (list fbyte)) :
  (∀ π, length (Tπ π) = length fbs) → length fbs = union_size UL 𝔅l →
  (∀ π (j: fin (length 𝔅l)), vm !! fin_to_nat j = Some true →
     length (bt_bytes (tπs j π)) = syn_bsize (𝔅l !!ₗ j) ∧
     ∀ k, union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j) →
       bt_bytes (tπs j π) !! (k - union_offset UL 𝔅l j) = Tπ π !! k) →
  (∀ π k, ufree UL 𝔅l vm k → Tπ π !! k = fbs !! k) →
  (∀ π, union_tbuild UL 𝔅l fbs vm (λ j, bt_bytes (tπs j π)) = Tπ π) ∧
  union_tpin UL 𝔅l fbs vm tπs (λ π, bt_leaf (union_tbuild UL 𝔅l fbs vm (λ j, bt_bytes (tπs j π)))).
Proof.
  intros Hl Hs Hf Hfr.
  have E : ∀ π, union_tbuild UL 𝔅l fbs vm (λ j, bt_bytes (tπs j π)) = Tπ π.
  { intros π. apply union_tbuild_agree; [apply Hl| |apply Hfr]. intros j k Hj Hk _. by apply (Hf π j Hj). }
  split; [done|]. intros π. rewrite /bt_leaf /= E. split_and!; [apply Hl| |apply Hfr].
  intros j Hj. destruct (Hf π j Hj) as [Hlj Hfj]. apply list_eq=> k.
  destruct (decide (k < syn_bsize (𝔅l !!ₗ j))) as [Hk|Hk].
  - rewrite fslice_lookup // -Hfj; [|lia]. f_equal. lia.
  - rewrite /fslice /list_slice lookup_take_ge; [|lia]. symmetry. apply lookup_ge_None. lia.
Qed.

(** The bytes [Bi] of the field [i] in the bytes [T] of a union, from its pins. *)
Lemma union_tpin_field UL 𝔅l fbs vm (tπs: fin (length 𝔅l) → proph btree) tπ π (j: fin (length 𝔅l)) :
  union_tpin UL 𝔅l fbs vm tπs tπ → length fbs = union_size UL 𝔅l → vm !! fin_to_nat j = Some true →
  length (bt_bytes (tπs j π)) = syn_bsize (𝔅l !!ₗ j) ∧
  list_inserts (union_offset UL 𝔅l j) (bt_bytes (tπs j π)) (bt_bytes (tπ π)) = bt_bytes (tπ π) ∧
  ∀ k, union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j) →
    bt_bytes (tπs j π) !! (k - union_offset UL 𝔅l j) = bt_bytes (tπ π) !! k.
Proof.
  intros Htp Hs Hj. destruct (Htp π) as (Hl & Hf & _). rewrite -(Hf j Hj).
  have Hb := union_offset_bound UL 𝔅l j.
  split_and!.
  - rewrite /fslice /list_slice length_take length_drop. lia.
  - apply list_inserts_slice_self.
  - intros k Hk. rewrite fslice_lookup; [|lia]. f_equal. lia.
Qed.

(** A function on [fin n] with the value at [i] replaced. *)
Definition fin_upd {n} {A} (f: fin n → A) (i: fin n) (a: A) : fin n → A :=
  λ j, if decide (j = i) then a else f j.
Lemma fin_upd_eq {n} {A} (f: fin n → A) i a : fin_upd f i a i = a.
Proof. rewrite /fin_upd. by case_decide. Qed.
Lemma fin_upd_ne {n} {A} (f: fin n → A) i a j : j ≠ i → fin_upd f i a j = f j.
Proof. rewrite /fin_upd. by case_decide. Qed.

Lemma uf_pat_self {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) i :
  uf_pat os i !! fin_to_nat i = Some true.
Proof. rewrite /uf_pat list_lookup_insert //. rewrite length_hcmap. apply fin_to_nat_lt. Qed.

(** Under [unosibs], the only valid field is [i]. *)
Lemma uf_pat_nosibs_only {F: syn_type → Type} {𝔄l} (os: hlist (λ 𝔄, option (F 𝔄)) 𝔄l) i (j: fin (length 𝔄l)) :
  unosibs os i → uf_pat os i !! fin_to_nat j = Some true → j = i.
Proof.
  intros Hn Hj. destruct (decide (j = i)) as [->|Hji]; [done|]. exfalso.
  apply Is_true_true in Hn. have Hn' := proj1 (unosibs_spec os i) Hn j Hji.
  rewrite /uf_pat list_lookup_insert_ne in Hj; [|by intros ?%fin_to_nat_inj].
  rewrite hcmap_lookup Hn' in Hj. done.
Qed.


Section pctx_tree.
  Context `{!typeG Σ}.

  (** The hole is below no reference (no unique borrow, shared reference or resolved unique
      borrow): an owned path, possibly through opened nodes. *)
  Fixpoint pctx_no_ref {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole => true
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PElem _ K
    | PConcatL K _ _ | PConcatR _ K _ | PAsSlice _ _ K | POpened _ _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_no_ref K
    | PUniq _ _ | PShr _ _ | PResUniq _ _ => false
    end.
  Class PctxNoRef {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop := pctx_no_ref_holds : pctx_no_ref K.

  Lemma pctx_owned_noref {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_owned K → pctx_no_ref K.
  Proof. induction K; simpl; try done; auto. Qed.
  Global Instance pctx_owned_path_noref {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxOwnedPath K → PctxNoRef K.
  Proof. apply pctx_owned_noref. Qed.

  (** A context in a region (no pointer step) is below no reference. *)
  Lemma pctx_in_region_noref {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_in_region K → pctx_no_ref K.
  Proof. induction K; simpl; try done; auto. Qed.

  Lemma fields_bnode_length {𝔅l} offsets
      (cs: hlist (λ 𝔅, lpat → prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ) 𝔅l)
      ps rs tπs d g tid l :
    fields_bnode offsets cs ps rs tπs d g tid l ⊢ ⌜length tπs = length 𝔅l⌝.
  Proof.
    induction cs as [|𝔅 𝔅l c cs IH] in offsets, ps, rs, tπs |- *; simpl; [iIntros (Hn); by subst|].
    destruct offsets as [|o offsets], tπs as [|tπ tπs]; [by iIntros "[]"..|].
    iIntros "[_ H]". iDestruct (IH with "H") as %Hl. iPureIntro. simpl. lia.
  Qed.

  (** A struct with a distinguished field, at byte trees. *)
  Lemma ltype_obown_gstruct_field {iv: bool} {o} bk v m {𝔄lb 𝔄 𝔄la} L u (lb: hlist lty 𝔄lb) (lt: lty 𝔄)
      (la: hlist lty 𝔄la) p r rsb rsa tπ d g tid l :
    ltype_obownb bk o false v iv (GStructLty L u (lb h++ lt +:: la)) m
      (PatStruct (hcmap (λ _ lt, lty_pat lt) lb ++ p :: hcmap (λ _ lt, lty_pat lt) la))
      (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa))) tπ d g tid l ⊣⊢
    ∃ tπsb tπk tπsa bs,
      ⌜∀ π, tπ π = struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa))))) (tπsb ++ tπk :: tπsa) bs π⌝ ∗
      fields_obownb bk o iv m (take (length 𝔄lb) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa)))))) lb rsb tπsb d g tid l ∗
      ltype_obownb bk o false (v && u && hnilb la) iv lt m p r tπk d g tid
        (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa)))) (length 𝔄lb)) ∗
      fields_ogbownb bk o (v && u) iv m (drop (S (length 𝔄lb)) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa)))))) la rsa
        tπsa d g tid l ∗
      struct_vpad_atb bk L u (𝔄lb ++ 𝔄 :: 𝔄la)
        (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa)))) l bs.
  Proof.
    have Hd : ∀ pm, drop (length 𝔄lb) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) pm) =
        struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) pm (length 𝔄lb) :: drop (S (length 𝔄lb)) (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) pm).
    { intros. apply drop_S, struct_goffset_lookup. rewrite length_app /=. lia. }
    specialize (Hd (prfn_pmeta (𝔄:=gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la)) (inr (papp (Yl:=𝔄 :: 𝔄la) rsb (r -:: rsa))))).
    have Hps : take (length 𝔄lb) (hcmap (λ _ lt, lty_pat lt) lb ++ p :: hcmap (λ _ lt, lty_pat lt) la) =
        hcmap (λ _ lt, lty_pat lt) lb by rewrite take_app_length' // length_hcmap_pat.
    have Hps' : drop (length 𝔄lb) (hcmap (λ _ lt, lty_pat lt) lb ++ p :: hcmap (λ _ lt, lty_pat lt) la) =
        p :: hcmap (λ _ lt, lty_pat lt) la by rewrite drop_app_length' // length_hcmap_pat.
    destruct v, u; (destruct la as [|𝔄c 𝔄la' lc la'];
      [rewrite /= /struct_bnodeb hmap_lastb_app_last /=
      |rewrite /= /struct_bnodeb hmap_lastb_app_cons /=;
       try rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m))]);
      rewrite /fields_ogbownb /fields_obownb /=;
      (iSplit;
       [iIntros "(%tπs & %bs & %Htπ & F & P)";
        rewrite fields_bnode_app_gen Hps Hps' Hd /=;
        iDestruct "F" as "[Fb Fa]";
        destruct (drop (length 𝔄lb) tπs) as [|tπk tπsa] eqn:E; [by iDestruct "Fa" as "[]"|];
        iDestruct "Fa" as "[K Fa]";
        iExists (take (length 𝔄lb) tπs), tπk, tπsa, bs; iFrame;
        iPureIntro; intros π; by rewrite Htπ -E take_drop
       |iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & Fb & K & Fa & P)";
        iDestruct (fields_bnode_length with "Fb") as %Hlb;
        iExists (tπsb ++ tπk :: tπsa), bs; iSplit; [done|];
        rewrite fields_bnode_app_gen Hps Hps' Hd take_app_length' ?drop_app_length' //=;
        iFrame]).
  Qed.

  Lemma enum_rest_atb_ok bk EL 𝔅l i l b1 b2 :
    enum_rest_atb bk EL 𝔅l i l b1 b2 ⊢ ⌜enum_rest_ok EL 𝔅l i b1 b2⌝.
  Proof. rewrite enum_rest_atb_eq. iIntros "(_ & _ & $ & _)". Qed.

  Lemma andb_fat_comm (u b v: bool) : u && b && v = v && u && b.
  Proof. by destruct u, b, v. Qed.

  (** ** Unions: the ghost part and the frozen bytes of the fields *)

  Lemma union_ty_own_laterN_split {𝔄l} UL (tyl: typel 𝔄l) m cs xs d g tid :
    ▷^m (union_ty UL tyl).(ty_gho_own) (cs, xs) d g tid ⊢
    [∗ list] j ∈ fin_enum (length 𝔄l), ▷^m oprop (λ y, (tyl +!! j).(ty_gho_own) y d g tid) (xs -!! j).
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in xs |- *; [by iIntros "_"|].
    destruct xs as [o xs]. rewrite /= big_sepL_fmap /=. iIntros "H".
    iDestruct (bi.laterN_sep with "H") as "[$ B]". by iApply IH.
  Qed.

  Lemma bytes_frz_fval_eq {𝔄} (ty: type 𝔄) l x x' fbs :
    ty.(ty_fval) x = ty.(ty_fval) x' → bytes_frz ty l x fbs ⊣⊢ bytes_frz ty l x' fbs.
  Proof.
    intros Hx. apply bytes_frz_iff; [done| |].
    - intros R. rewrite /ty_fbytes Hx. done.
    - intros R fv fv' _ Hfv Hfv'. rewrite Hx Hfv' in Hfv. by injection Hfv as ->.
  Qed.

  (** ** The field step of an unfolded union ([PUnionF]) at byte trees *)

  Lemma big_sepL_fin_enum_split {n} (i: fin n) (Φ: fin n → iProp Σ) :
    ([∗ list] j ∈ fin_enum n, Φ j) ⊣⊢
    Φ i ∗ [∗ list] j ∈ fin_enum n, if decide (j = i) then True else Φ j.
  Proof.
    revert i Φ. induction n as [|n IH]; intros i Φ; [inv_fin i|]. cbn [fin_enum]. rewrite !big_sepL_cons !big_sepL_fmap.
    inv_fin i.
    - case_decide as H0; [|done].
      have E : ∀ j: fin n, (if decide (FS j = 0%fin) then True else Φ (FS j))%I ⊣⊢ Φ (FS j).
      { intros j. case_decide as H1; [inversion H1|done]. }
      setoid_rewrite E. iSplit; [iIntros "[$ $]"|iIntros "($ & _ & $)"].
    - intros i. case_decide as H0; [inversion H0|]. rewrite (IH i).
      have E : ∀ j: fin n, (if decide (FS j = FS i) then True else Φ (FS j))%I ⊣⊢
          (if decide (j = i) then True else Φ (FS j))%I.
      { intros j. case_decide as H1; case_decide as H2; try done; exfalso;
          [apply H2; by apply Fin.FS_inj|apply H1; by subst]. }
      setoid_rewrite E. iSplit; iIntros "(A & B & C)"; iFrame.
  Qed.

  (** The valid fields of the interpretations of the fields of a union. *)
  Lemma ults_bcs_vm o c m {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) :
    hcmap (λ _ oc, bool_decide (is_Some oc)) (ults_bcs o c m lts) =
      hcmap (λ _ ol, bool_decide (is_Some ol)) lts.
  Proof.
    rewrite /ults_bcs. induction lts as [|𝔄 𝔄l ol lts IH]; [done|]. simpl. f_equal; [|done].
    by destruct ol.
  Qed.

  (** The valid entries of an unfolded union whose field [i] is the hole. *)
  Lemma upat_p_uentries {𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) i ζm q
      (xs: plist (λ 𝔅, option (~~𝔅)) 𝔄l) (rC: prfn (𝔄l !!ₗ i)) :
    upat_p xs = uf_pat os i →
    upat_p (pset (uentries_rfn os ζm q xs) i (Some rC)) = uf_pat os i.
  Proof.
    intros Hp. apply uf_pat_spec in Hp as [_ Hj]. apply uf_pat_spec. split.
    - rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
    - intros j Hji. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // uentries_rfn_lookup.
      have Hjj := Hj j Hji. destruct (os +!! j), (xs -!! j); rewrite /is_Some in Hjj |- *; naive_solver.
  Qed.

  (** The split law of the field step: an unfolded union whose field [i] is [C] is the node
      without the field ([pctx_obgownb] at [PUnionF]) and the field at the backend of the
      storage. *)
  Lemma ltype_obown_union_field {o} bk v iv m {𝔄l} UL (tyl: typel 𝔄l) os i (C: lty (𝔄l !!ₗ i)) P
      (x: ~~(unionₛ UL 𝔄l)) rC ζm q tπ d g tid l :
    upat_p x.2 = uf_pat os i →
    ltype_obownb bk o false v iv (UnionLty UL tyl (hlist_set os i (Some C))) m
      (PatSum (PatStruct (<[fin_to_nat i := P]> (usib_pats os))))
      (inr (x.1, pset (uentries_rfn os ζm q x.2) i (Some rC))) tπ d g tid l ⊣⊢
    ⌜uapart UL 𝔄l (uf_pat os i)⌝ ∗
    ∃ γ fbs (tπs: fin (length 𝔄l) → proph btree),
      ⌜length fbs = union_size UL 𝔄l ∧ thin_ptr_aligned l (syn_align (unionₛ UL 𝔄l)) ∧
        union_tpin UL 𝔄l fbs (uf_pat os i) tπs tπ ∧ union_frest UL 𝔄l x.1 (uf_pat os i) fbs ∧
        union_cpins UL x.1 (pset (uentries_rfn os ζm q x.2) i (Some rC)) tπ ∧
        union_tdep 𝔄l (uf_pat os i) tπs tπ ∧
        union_msep UL (pset (uentries_rfn os ζm q x.2) i (Some rC)) ∧
        uxnd (uf_pat os i) (<[fin_to_nat i := slty_vexcl None C rC]> (ults_vexcl os (uentries_rfn os ζm q x.2)))⌝ ∗
      ⌜γ ∈ (↑bkN : coPset)⌝ ∗ vc_sto γ (bkb bk) ∗
      bkslots γ l fbs (uslots UL 𝔄l (uf_pat os i)
        (union_excl UL 𝔄l (<[fin_to_nat i := slty_vexcl None C rC]> (ults_vexcl os (uentries_rfn os ζm q x.2))))) ∗
      ([∗ list] j ∈ fin_enum (length 𝔄l), if decide (j = i) then True else
        uchild (ults_bcs o false m os +!! j) (γ :: bk) (default PatLeaf (usib_pats os !! fin_to_nat j))
          (uentries_rfn os ζm q x.2 -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j)) ∗
      ltype_obownb (γ :: bk) o false false false C m P rC (tπs i) d g tid (l +ₗ union_offset UL 𝔄l i).
  Proof.
    intros Hp. cbn [ltype_obownb]. rewrite /union_cnode -/(ults_bcs o false m (hlist_set os i (Some C))).
    rewrite ults_bcs_vm uf_pat_plug upat_p_uentries // ults_vexcl_set.
    have Hlen : fin_to_nat i < length (usib_pats os).
    { rewrite /usib_pats length_hcmap. apply fin_to_nat_lt. }
    have Hs : ∀ (γ: dflag_id) (tπs: fin (length 𝔄l) → proph btree),
      ([∗ list] j ∈ fin_enum (length 𝔄l), uchild (ults_bcs o false m (hlist_set os i (Some C)) +!! j)
          (γ :: bk) (pat_nth (pat_sum (PatSum (PatStruct (<[fin_to_nat i:=P]> (usib_pats os))))) j)
          (pset (uentries_rfn os ζm q x.2) i (Some rC) -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j)) ⊣⊢
      ([∗ list] j ∈ fin_enum (length 𝔄l), if decide (j = i) then True else
          uchild (ults_bcs o false m os +!! j) (γ :: bk) (default PatLeaf (usib_pats os !! fin_to_nat j))
            (uentries_rfn os ζm q x.2 -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j)) ∗
      ltype_obownb (γ :: bk) o false false false C m P rC (tπs i) d g tid (l +ₗ union_offset UL 𝔄l i).
    { intros γ tπs. rewrite (big_sepL_fin_enum_split i) bi.sep_comm. f_equiv.
      - apply big_sepL_proper. intros k j _. case_decide as Hj; [done|].
        rewrite /ults_bcs !hmap_hlookup hlookup_hlist_set_ne // (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //.
        rewrite /pat_nth /= list_lookup_insert_ne //. by intros ?%fin_to_nat_inj.
      - rewrite /ults_bcs hmap_hlookup hlookup_hlist_set (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))).
        rewrite /pat_nth /= list_lookup_insert //. }
    setoid_rewrite Hs.
    iSplit.
    - iIntros "(_ & $ & %γ & %fbs & %tπs & $ & $ & $ & $ & H & $)". done.
    - iIntros "($ & %γ & %fbs & %tπs & $ & $ & $ & $ & $ & H)". iFrame. done.
  Qed.


  Lemma big_sepL2_imap_l' {A B C} (f: nat → A → B) (Φ: nat → B → C → iProp Σ) (xs: list A)
      (ys: list C) :
    ([∗ list] j ↦ e; y ∈ imap f xs; ys, Φ j e y) ⊣⊢ [∗ list] j ↦ x; y ∈ xs; ys, Φ j (f j x) y.
  Proof.
    induction xs as [|x xs IH] in f, Φ, ys |- *; [done|]. destruct ys as [|y ys]; [done|].
    simpl. f_equiv. apply (IH (λ n, f (S n)) (λ n, Φ (S n))).
  Qed.

  (** A big separating conjunction whose element [k] is trivial, with another element at [k]. *)
  Lemma big_sepL2_insert_triv_l {A B} (Φ: nat → A → B → iProp Σ) (xs: list A) (ys: list B) k v :
    (∀ x y, Φ k x y ⊣⊢ emp) →
    ([∗ list] j ↦ x; y ∈ <[k := v]> xs; ys, Φ j x y) ⊣⊢ [∗ list] j ↦ x; y ∈ xs; ys, Φ j x y.
  Proof.
    induction xs as [|x xs IH] in k, ys, Φ |- *; intros HΦ; [done|].
    destruct ys as [|y ys]; [by destruct k|].
    destruct k as [|k]; simpl.
    - by rewrite !HΦ.
    - f_equiv. by apply (IH (λ j, Φ (S j)) ys k).
  Qed.
  Lemma big_sepL2_insert_triv_r {A B} (Φ: nat → A → B → iProp Σ) (xs: list A) (ys: list B) k v :
    (∀ x y, Φ k x y ⊣⊢ emp) →
    ([∗ list] j ↦ x; y ∈ xs; <[k := v]> ys, Φ j x y) ⊣⊢ [∗ list] j ↦ x; y ∈ xs; ys, Φ j x y.
  Proof.
    induction xs as [|x xs IH] in k, ys, Φ |- *; intros HΦ.
    { destruct ys as [|y ys]; [done|]. by destruct k. }
    destruct ys as [|y ys]; [by destruct k|].
    destruct k as [|k]; simpl.
    - by rewrite !HΦ.
    - f_equiv. by apply (IH (λ j, Φ (S j)) ys k).
  Qed.

  (** The elements of a focused slice place ([sliceat_bnode]): the other elements and the
      focused element [k]. *)
  Lemma elems_bnode_focus {𝔅 A} k (c cx: prfn 𝔅 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (f fx: nat → A → prfn 𝔅) (xs: list A) w tπs d g tid l :
    k < length xs →
    elems_bnode (λ j, if decide (j = k) then cx else c)
      (imap (λ j x, if decide (j = k) then fx j x else f j x) xs) tπs d g tid l ⊣⊢
    ∃ tπk, ⌜tπs !! k = Some tπk⌝ ∗
      ([∗ list] j ↦ x; tπj ∈ xs; tπs, if decide (j = k) then emp else
        c (f j x) tπj d g tid (l +ₗ (j * syn_bsize 𝔅)%nat)) ∗
      cx (fx k (nth k xs w)) tπk d g tid (l +ₗ (k * syn_bsize 𝔅)%nat).
  Proof.
    intros Hk. rewrite /elems_bnode big_sepL2_imap_l'. iSplit.
    - iIntros "E". iDestruct (big_sepL2_length with "E") as %Hn.
      destruct (lookup_lt_is_Some_2 tπs k) as [tπk Htk]; [lia|].
      iExists tπk. iSplit; [done|].
      rewrite (big_sepL2_delete _ xs tπs k (nth k xs w) tπk); [|by apply nth_lookup_lt|done].
      destruct (decide (k = k)) as [_|]; [|done]. iDestruct "E" as "[$ E]".
      iApply (big_sepL2_mono with "E"). intros j ?? _ _. by destruct (decide (j = k)).
    - iIntros "(%tπk & %Htk & E & X)".
      iEval (rewrite (big_sepL2_delete _ xs tπs k (nth k xs w) tπk); [|by apply nth_lookup_lt|done]).
      destruct (decide (k = k)) as [_|]; [|done]. iFrame "X".
      iApply (big_sepL2_mono with "E"). intros j ?? _ _. by destruct (decide (j = k)).
  Qed.

  (** The trees of the other elements of a focused slice place at a valid range have the size
      of an element. *)
  Lemma sibs_bown_len {iv: bool} {𝔄} bk (lt0: lty 𝔄) m k (xs: list (~~𝔄)) ζm q tπs d g tid l :
    ptr_valid_range l (length xs * syn_bsize 𝔄) →
    ([∗ list] j ↦ x; tπj ∈ xs; tπs, if decide (j = k) then emp else
      ltype_obownb bk true false false iv lt0 m (lty_pat lt0) (lty_rfn lt0 x ζm (fcode j ++ q)) tπj d g
        tid (l +ₗ (j * syn_bsize 𝔄)%nat)) ⊢
    ⌜∀ π j tπj, j ≠ k → tπs !! j = Some tπj → length (bt_bytes (tπj π)) = syn_bsize 𝔄⌝.
  Proof.
    iIntros (Hl) "S". iDestruct (big_sepL2_length with "S") as %Hn.
    iAssert ([∗ list] j ↦ x; tπj ∈ xs; tπs, ⌜j ≠ k → ∀ π, length (bt_bytes (tπj π)) = syn_bsize 𝔄⌝)%I
      with "[S]" as "S".
    { iApply (big_sepL2_impl with "S"). iIntros "!>" (j xj tπj Hxj Htj) "Sj".
      case_decide as Hj; [iPureIntro; by intros ?|].
      have Hjn : j < length xs by eapply lookup_lt_Some.
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hjn. }
      have Hs0 : syn_sized 𝔄 by eapply ptr_valid_range_sized.
      iDestruct (ltype_bown_len with "Sj") as %Hlen; [by rewrite syn_vbsize_sized|].
      iPureIntro. intros _ π. rewrite Hlen syn_vbsize_sized //. }
    iDestruct (big_sepL2_pure_1 with "S") as %H. iPureIntro. intros π j tπj Hj Htj.
    have Hjn : j < length xs by rewrite Hn; eapply lookup_lt_Some.
    destruct (lookup_lt_is_Some_2 xs j Hjn) as [xj Hxj]. by apply (H j xj tπj).
  Qed.

  (** Closing a plugged place at byte trees: the hole and the rest give the place. *)
  Lemma ltype_obown_gplug_close {iv: bool} {o 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoRef K} `{!PctxSwf K} bk v
      (lt: lty 𝔅) m p r x ζm q tπh bkh tπ d g tid l :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_mode K m) p r tπh (pctx_depth K d) g tid
      (pctx_thin_ptr K (lty_size lt) x l) ∗
    pctx_obgownb bk o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh (lty_vxexcl lt r) bkh tπ d g tid l ⊢
    ltype_obownb bk o false v iv (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ d g tid l.
  Proof.
    rename select (PctxNoRef K) into HK. rewrite /PctxNoRef in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm].
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, HK, Hsw, Htm, v, lt, p, r, tπh, m, x, q, d, l, tπ |- *;
      intros Hlsh Hpmx; simpl in HK, Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end).
    - iIntros "[H [-> ->]]". done.
    - (* a field *)
      destruct Htm as [Htp Htm].
      cbn [pctx_plug pctx_pat pctx_rfn].
      rewrite (ltype_obown_gstruct_field bk).
      rewrite (pctx_rfn_rpmeta (GPField L u lb K la) x ζm q r); [|done|simpl; by split].
      cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x (prfn_pmeta r)) //.
      iIntros "[H (%tπsb & %tπk & %tπsa & %bs & %Htπ & _ & Fb & Fr & Fa & P)]".
      iExists tπsb, tπk, tπsa, bs. iFrame "Fb Fa P". iSplit; [done|].
      iApply (IH with "[H Fr]"); [done..|]. cbn [pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      rewrite andb_fat_comm. iFrame.
    - (* an owned pointer *)
      destruct x as [[l' bs] y]. cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      iIntros "[H (%tπ' & Pt & %Hok & #Vp & Fr & %Hd & %Hpin & %Hpin2 & _ & Rest)]".
      have Hpm : prfn_pmeta (pctx_rfn K y ζm (false :: q) r) = pctx_rpmeta K y (prfn_pmeta r).
      { by apply pctx_rfn_rpmeta. }
      rewrite /= /own_bnodeb. iExists tπ'. rewrite Hpm oroot_ok_m oroot_fr_m /vptr_ok.
      change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r). rewrite Hpm.
      iFrame "Pt Fr Vp". iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      iApply (IH with "[H Rest]"); [done..|]. iFrame.
    - (* a sum *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[_ []]"].
      cbn [ltype_obownb]. rewrite sum_bnodeb_sum. iIntros "[H (%b1 & %b2 & %tπ' & %Htπ & Rest & Fr)]".
      iExists b1, b2, tπ'. iFrame "Rest". iSplit; [done|].
      have Hpmy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpmx.
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - by iIntros "[_ []]".
    - by iIntros "[_ []]".
    - by iIntros "[_ []]".
    - (* the left part of a slice *)
      destruct Hsw as (Hs & Hsh & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H [%Hp (%tπ1 & %tπ2 & %Htπ & Fr & R)]]".
      rewrite /= /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      rewrite take_app_length' ?drop_app_length'; [|by rewrite (length_pctx_rfn K) // length_take_le; lia..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iSplit; [iPureIntro; naive_solver|]. iExists tπ1, tπ2. iSplit; [done|]. iFrame "R".
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* the right part of a slice *)
      destruct Hsw as (Hsh & Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H [%Hp (%tπ1 & %tπ2 & %Htπ & _ & L & Fr)]]".
      rewrite /= /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_pshape // length_take_le; lia..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iSplit; [iPureIntro; naive_solver|]. iExists tπ1, tπ2. iSplit; [done|]. iFrame "L".
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* the element of a slice of one element *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H [%Hl (%tπ1 & %Htπ & Fr)]]".
      destruct x as [|x0 [|x1 xs]]; [done| |done]. simpl.
      iSplit; [done|]. iExists [tπ1]. iSplit; [done|].
      rewrite /elems_bnode big_sepL2_singleton /pat_nth /= ?Nat.mul_0_l shift_thin_ptr_0_nat.
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* the slice place of an array *)
      destruct Hsw as (Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H (%Hp & Fr & P)]".
      rewrite /= /asslice_bnode parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
      rewrite -(pctx_rfn_sstep K) //. iFrame "P".
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* a union *)
      cbn [pctx_plug pctx_pat pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H Fr]". destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iDestruct "Fr" as "[]"].
      iDestruct "Fr" as (Hp Hap γ fbs tπs Hpure Hγ) "(Sto & Sl & Sibs & Fr)".
      iDestruct (pctx_obgownb_in with "Fr") as %Hin.
      rewrite (pctx_rfn_union tyl os i w K x y) //. iApply ltype_obown_union_field; [done|].
      iSplit; [done|]. iExists γ, fbs, tπs. rewrite slty_vexcl_plug //.
      destruct Hpure as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9). iFrame "Sto Sl Sibs".
      iSplit; [done|]. iSplit; [done|].
      have Hpmy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpmx.
      iApply (IH with "[H Fr]"); [done..|]. rewrite /union_get Hy. iFrame.
    - (* an opened node *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H [Tok Fr]]". rewrite /= /opened_bnode. iFrame "Tok".
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* a part seen as an array *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H [[%Hl %Hk0] Fr]]". rewrite /= /asarray_bnode arr_rfn_len //.
      rewrite arr_join_split; [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape].
      iSplit; [done|]. iApply (IH with "[H Fr]"); [done..|]. iFrame.
    - (* the focused element of a slice *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      iIntros "[H ([%Hp %Hk] & %tπs & %tπk & %Htk & %Htπ & _ & Sibs & Fr)]".
      cbn [ltype_obownb]. rewrite /sliceat_bnode /pat_nth /=.
      iSplit; [iPureIntro; rewrite length_imap; by split|]. iExists tπs. iSplit; [done|].
      rewrite (elems_bnode_focus (px_len px 0) _ _ _ _ x w) //.
      iExists tπk. iSplit; [done|]. iFrame "Sibs".
      iApply (IH with "[H Fr]"); [done..|]. iFrame.
  Qed.

  (** The fields before a field of a struct at a valid range are at valid ranges. *)
  Lemma gstruct_before_valid L u 𝔄lb 𝔄 𝔄la (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) l :
    ptr_valid_range l (syn_vbsize x) →
    ∀ j (o': nat) X, struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) !! j = Some o' → 𝔄lb !! j = Some X →
      ptr_valid_range (l +ₗ o') (syn_bsize X).
  Proof.
    intros Hl j o' X Ho HX. destruct u; last first.
    { have Hb := struct_fields_bounds L (𝔄lb ++ 𝔄 :: 𝔄la).
      have Hj : struct_fields L (𝔄lb ++ 𝔄 :: 𝔄la) !! j = Some (struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) j, syn_mty X).
      { rewrite /struct_fields lookup_zip_with struct_offset_lookup;
          [|rewrite length_app /=; apply lookup_lt_Some in HX; lia].
        by rewrite /= list_lookup_fmap lookup_app_l ?HX; [|by eapply lookup_lt_Some]. }
      rewrite /struct_goffsets struct_offset_lookup in Ho; [|rewrite length_app /=; apply lookup_lt_Some in HX; lia].
      injection Ho as <-. eapply ptr_valid_range_shift; [exact Hl|].
      have := Forall_lookup_1 _ _ _ _ Hb Hj. done. }
    destruct 𝔄la as [|𝔅 𝔄la'].
    - have Hb := tstruct_fields_vbound L 𝔄lb 𝔄 x.
      have Hz : zip (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x)) ((syn_mty <$> 𝔄lb) ++ [syn_vmty (plast x)]) !! j =
          Some (o', syn_mty X).
      { rewrite lookup_zip_with. change (struct_goffsets L true (𝔄lb ++ [𝔄]) (syn_pmeta x)) with (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x)) in Ho.
        rewrite Ho /= lookup_app_l; [|rewrite length_fmap; by eapply lookup_lt_Some].
        by rewrite list_lookup_fmap HX. }
      eapply ptr_valid_range_shift; [exact Hl|]. have := Forall_lookup_1 _ _ _ _ Hb Hz. done.
    - have Hne : 𝔅 :: 𝔄la' ≠ [] by done.
      destruct (exists_last Hne) as (𝔄m & 𝔗 & Heq).
      have E : 𝔄lb ++ 𝔄 :: 𝔅 :: 𝔄la' = (𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗] by rewrite Heq -app_assoc.
      revert x Hl Ho. rewrite E. intros x Hl Ho.
      have Hb := tstruct_fields_vbound L (𝔄lb ++ 𝔄 :: 𝔄m) 𝔗 x.
      have Hz : zip (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x))
          ((syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) ++ [syn_vmty (plast x)]) !! j = Some (o', syn_mty X).
      { rewrite lookup_zip_with.
        change (struct_goffsets L true ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x)) with (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x)) in Ho.
        rewrite Ho /= lookup_app_l; [|rewrite length_fmap length_app /=; apply lookup_lt_Some in HX; lia].
        rewrite list_lookup_fmap lookup_app_l ?HX //. by eapply lookup_lt_Some. }
      eapply ptr_valid_range_shift; [exact Hl|]. have := Forall_lookup_1 _ _ _ _ Hb Hz. done.
  Qed.

  (** The trees of fields at valid ranges have the sizes of the fields. *)
  Lemma fields_obown_len {iv: bool} {o} bk m {𝔄l} offsets (lts: hlist lty 𝔄l) rs tπs d g tid l :
    (∀ j (o': nat) X, offsets !! j = Some o' → 𝔄l !! j = Some X → ptr_valid_range (l +ₗ o') (syn_bsize X)) →
    fields_obownb bk o iv m offsets lts rs tπs d g tid l ⊢
    ⌜∀ π j t X, ((λ tπ, tπ π) <$> tπs) !! j = Some t → 𝔄l !! j = Some X →
      length (bt_bytes t) = syn_bsize X⌝.
  Proof.
    rewrite /fields_obownb.
    induction lts as [|𝔄 𝔄l lt lts IH] in iv, offsets, rs, tπs |- *; intros Hv; simpl.
    { iIntros (->). iPureIntro. intros π j t X _ HX. done. }
    destruct offsets as [|o0 offsets], tπs as [|tπ tπs]; [by iIntros "[]"..|].
    destruct rs as [r rs]. iIntros "[H F]".
    have Hv0 := Hv 0 o0 𝔄 eq_refl eq_refl.
    have Hs : syn_sized 𝔄 by eapply ptr_valid_range_sized.
    iDestruct (ltype_bown_len with "H") as %Hl0; [by rewrite syn_vbsize_sized|].
    iDestruct (IH with "F") as %Hl1; [intros j o' X; apply (Hv (S j))|].
    iPureIntro. intros π [|j] t X Ht HX; simpl in Ht, HX.
    - injection Ht as <-. injection HX as <-. rewrite Hl0. by rewrite syn_vbsize_sized.
    - by eapply Hl1.
  Qed.

  (** The size of the value of a plugged place is that of the value of the root. *)
  Lemma pctx_rfn_vbsize {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q r :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    syn_vbsize (prfn_wit (pctx_rfn K x ζm q r)) = syn_vbsize x.
  Proof.
    intros Hw Ht Hpm. apply syn_vbsize_pmeta.
    change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r).
    rewrite pctx_rfn_rpmeta //. by apply pctx_rpmeta_get.
  Qed.

  (** Opening a plugged place at byte trees, in a region at a valid range: the hole and the
      rest. *)
  Lemma ltype_obown_gplug_open {iv: bool} {o 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoRef K} `{!PctxSwf K} bk v
      (lt: lty 𝔅) m p r x ζm q tπ d g tid l :
    prfn_lshape lt r → prfn_pmeta r = syn_pmeta (pctx_get K x) → ptr_valid_range l (syn_vbsize x) →
    ltype_obownb bk o false v iv (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ d g tid l ⊢
    ∃ tπh bkh, ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_mode K m) p r tπh
      (pctx_depth K d) g tid (pctx_thin_ptr K (lty_size lt) x l) ∗
    pctx_obgownb bk o v iv K (lty_size lt) (prfn_pmeta r) m x ζm q r tπh (lty_vxexcl lt r) bkh tπ d g tid l ∗
    ⌜∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)⌝.
  Proof.
    rename select (PctxNoRef K) into HK. rewrite /PctxNoRef in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm].
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, HK, Hsw, Htm, v, lt, p, r, m, x, q, d, l, tπ |- *;
      intros Hlsh Hpm Hl; simpl in HK, Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end).
    - iIntros "H". iDestruct (ltype_bown_len with "H") as %Hl'.
      { by rewrite (syn_vbsize_pmeta (prfn_wit r) x). }
      iExists tπ, bk. iFrame. iPureIntro. split; [done|]. intros π. rewrite Hl'.
      by apply syn_vbsize_pmeta.
    - (* a field *)
      destruct Htm as [Htp Htm]. set y := phd (psepr x).
      have Hpm' : prfn_pmeta r = syn_pmeta (pctx_get K y) by exact Hpm.
      iIntros "H". iDestruct (ltype_bown_len with "H") as %Hlt.
      { by rewrite (pctx_rfn_vbsize (GPField L u lb K la)). }
      rewrite (pctx_rfn_vbsize (GPField L u lb K la)) // in Hlt.
      iRevert "H". cbn [pctx_plug pctx_pat pctx_rfn].
      rewrite (ltype_obown_gstruct_field bk).
      rewrite (pctx_rfn_rpmeta (GPField L u lb K la) x ζm q r); [|done|simpl; by split].
      rewrite (pctx_rpmeta_get (GPField L u lb K la) x (prfn_pmeta r)) //.
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & Fb & Kid & Fa & P)".
      have Hly := struct_field_vbound L u 𝔄lb 𝔄f 𝔄la x l Hl. fold y in Hly.
      iDestruct (ltype_bown_len with "Kid") as %Hlk; [by rewrite pctx_rfn_vbsize|].
      rewrite pctx_rfn_vbsize // in Hlk.
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (fields_obown_len with "Fb") as %Hlb.
      { intros j o' X Ho HX. apply lookup_take_Some in Ho as [Ho _].
        by eapply (gstruct_before_valid L u 𝔄lb 𝔄f 𝔄la x l Hl). }
      destruct (gstruct_hole_disj L u 𝔄lb 𝔄f 𝔄la x l Hl) as (Hsz & Hbd & Hd). fold y in Hbd. fold y in Hd.
      have Hsl : (if u then mty_size (syn_vmty y) else syn_bsize 𝔄f) = syn_vbsize y.
      { destruct u.
        - apply (vmty_valid_size _ (l +ₗ struct_goffset L true (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb))).
          eapply ptr_valid_range_shift; [exact Hl|]. exact Hbd.
        - rewrite syn_vbsize_sized //. eapply ptr_valid_range_sized, ptr_valid_range_shift; [exact Hl|].
          exact Hbd. }
      have Hbs : length bs = syn_vbsize x.
      { rewrite -(Hlt inhabitant) Htπ /struct_tree /= length_fill_fields length_fmap //. }
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x (prfn_pmeta r)) //.
      iExists tπh, bkh. cbn [pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_get]. rewrite (andb_fat_comm u (hnilb la) v).
      iFrame "H". iSplit; [|done]. iExists tπsb, tπk, tπsa, bs. iFrame. iPureIntro.
      split; [done|]. intros π. split.
      { rewrite Hlk Hbs -Hsl. lia. }
      intros j o' t Hj Ho Ht.
      have [X HX] : is_Some (𝔄lb !! j).
      { apply lookup_lt_is_Some. rewrite length_fmap in Hj. lia. }
      have Hlt' := Hlb π j t X Ht HX.
      have Hz : zip (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (syn_bsize <$> 𝔄lb) !! j = Some (o', syn_bsize X).
      { by rewrite lookup_zip_with Ho /= list_lookup_fmap HX. }
      have := Hd j o' (syn_bsize X) ltac:(by eapply lookup_lt_Some) Hz.
      rewrite Hlt' Hlk -Hsl. done.
    - (* an owned pointer *)
      destruct x as [[l' bs] y]. cbn [pctx_get] in Hpm.
      have Hpmr : prfn_pmeta (pctx_rfn K y ζm (false :: q) r) = pctx_rpmeta K y (prfn_pmeta r)
        by apply pctx_rfn_rpmeta.
      cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
      iIntros "(%tπ' & Pt & %Hok & #Vp & %Hd & Fr & %Hpin & %Hpin2 & Kid)".
      have Hly : ptr_valid_range l' (syn_vbsize y).
      { destruct Hok as [Hv _]. by rewrite pctx_rfn_vbsize in Hv. }
      iDestruct (ltype_bown_len with "Kid") as %Hlk; [by rewrite pctx_rfn_vbsize|].
      rewrite pctx_rfn_vbsize // in Hlk.
      have Hbs : length bs = syn_vbsize y.
      { by rewrite -(Hlk inhabitant) Hpin prfn_breg_length. }
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr' & %Hlh)"; [done..|].
      iDestruct (pctx_obgownb_in with "Fr'") as %Hin.
      iDestruct (pctx_obgownb_umsep with "Fr'") as %Hms.
      iExists tπh, bkh. cbn [pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_get]. iFrame "H". iSplit; [|done].
      rewrite oroot_ok_m in Hok. change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r) in Hok.
      rewrite Hpmr in Hok.
      iEval (rewrite oroot_fr_m; change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r); rewrite Hpmr) in "Fr".
      iEval (rewrite Hpmr) in "Pt".
      iEval (rewrite /vptr_ok; change (syn_pmeta (prfn_wit ?r)) with (prfn_pmeta r); rewrite Hpmr) in "Vp".
      iExists tπ'. iFrame "∗#". iPureIntro. split; [done|]. split; [done|]. split; [done|]. split; [done|].
      intros Hreg π r'' Hr''. destruct (pctx_hfits_valid K y ζm (false :: q) l' Hreg Hin Hsw Htm Hly) as (Hf & Hb & Hs).
      rewrite -Hpm in Hf Hs. rewrite (prfn_bmask_plug K y ζm (false :: q) r r'') //.
      by rewrite Hlh Hbs Hs.
    - (* a sum *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      rewrite /psum_proj_or in Hpm |- *. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { iIntros "H". cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iDestruct "H" as "[]". }
      cbn [ltype_obownb]. rewrite sum_bnodeb_sum.
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & Kid)".
      have Hly : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [exact Hl|]. apply enum_offset_bound. }
      have Hs0 : syn_sized (𝔄l !!ₗ i) by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_vbsize y) by rewrite syn_vbsize_sized.
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. iExists b1, b2, tπ'. by iFrame.
    - done.
    - done.
    - done.
    - (* the left part of a slice *)
      destruct Hsw as (Hs & Hsh & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      cbn [ltype_obownb]. rewrite /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
      { iIntros "[% _]". naive_solver. }
      rewrite take_app_length' ?drop_app_length'; [|by rewrite (length_pctx_rfn K) // length_take_le..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & Kid & R)]".
      have Hly : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) (take (px_len px (length x)) x)).
      { eapply ptr_valid_range_le; [exact Hl|].
        change (length (take (px_len px (length x)) x) * syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s).
        apply Nat.mul_le_mono_r. rewrite length_take. lia. }
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. iSplit; [iPureIntro; naive_solver|]. iExists tπ1, tπ2. by iFrame.
    - (* the right part of a slice *)
      destruct Hsw as (Hsh & Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      cbn [ltype_obownb]. rewrite /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
      { iIntros "[% _]". naive_solver. }
      rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_pshape // length_take_le..].
      rewrite slice_join_pctx_rfn // lty_rfn_pshape_join //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & L & Kid)]".
      have Hly : ptr_valid_range (l +ₗ (px_len px (length x) * syn_bsize 𝔄s)%nat)
          (syn_vbsize (𝔄:=sliceₛ 𝔄s) (drop (px_len px (length x)) x)).
      { eapply ptr_valid_range_shift; [exact Hl|].
        change (px_len px (length x) * syn_bsize 𝔄s + length (drop (px_len px (length x)) x) * syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s).
        rewrite length_drop -Nat.mul_add_distr_r. apply Nat.mul_le_mono_r. lia. }
      have Hv1 : syn_vbsize (prfn_wit (lty_rfn l0 (take (px_len px (length x)) x) ζm (fcode 0 ++ q))) =
          (px_len px (length x) * syn_bsize 𝔄s)%nat.
      { rewrite -(lty_rfn_pshape_join l0) // prfn_wit_slice_join vbsize_wit_slice length_lty_rfn_pshape //.
        rewrite length_take Nat.min_l //. }
      iDestruct (ltype_bown_len with "L") as %Hl1.
      { rewrite Hv1. eapply ptr_valid_range_le; [exact Hl|].
        change (px_len px (length x) * syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s). by apply Nat.mul_le_mono_r. }
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. iSplit; [iPureIntro; naive_solver|]. iExists tπ1, tπ2. iFrame.
      iPureIntro. split; [done|]. intros π. by rewrite Hl1 Hv1.
    - (* the element of a slice of one element *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      destruct x as [|x0 [|x1 xs]]; cbn [ltype_obownb]; rewrite /array_bnode /=;
        [by iIntros "[% _]"| |by iIntros "[% _]"].
      iIntros "[_ (%tπs & %Htπ & Els)]". rewrite /elems_bnode.
      iDestruct (big_sepL2_length with "Els") as %Hn.
      destruct tπs as [|tπ1 [|]]; [done| |done].
      rewrite big_sepL2_singleton /pat_nth /= ?Nat.mul_0_l shift_thin_ptr_0_nat.
      have Hly : ptr_valid_range l (syn_bsize 𝔄s) by rewrite /syn_vbsize /= Nat.add_0_r in Hl.
      have Hs0 : syn_sized 𝔄s by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range l (syn_vbsize x0) by rewrite syn_vbsize_sized.
      iDestruct (IH with "Els") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. iSplit; [done|]. iExists tπ1. by iFrame.
    - (* the slice place of an array *)
      destruct Hsw as (Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      cbn [ltype_obownb]. rewrite /asslice_bnode parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
      rewrite -(pctx_rfn_sstep K) //.
      iIntros "[Kid P]".
      have Hy : syn_vbsize (𝔄:=sliceₛ 𝔄s) (array_to_list x) = (na * syn_bsize 𝔄s)%nat
        by rewrite /syn_vbsize length_array_to_list.
      have Hx : syn_vbsize x = (na * syn_bsize 𝔄s)%nat by rewrite syn_vbsize_sized // syn_bsize_array.
      have Hly : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) (array_to_list x)) by rewrite Hy -Hx.
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. by iFrame.
    - (* a union *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      case_decide as Hp; last first.
      { iIntros "H". cbn [ltype_obownb]. rewrite /union_cnode /prfn_dummy. by iDestruct "H" as "[]". }
      have [y Hy] := uf_pat_lookup _ _ _ Hp.
      rewrite /union_get Hy in Hpm |- *. cbn [default] in Hpm |- *.
      rewrite ltype_obown_union_field //.
      iIntros "(%Hap & %γ & %fbs & %tπs & %Hpure & %Hγ & Sto & Sl & Sibs & Kid)".
      have Hly : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite syn_vbsize_sized // syn_bsize_union.
        apply union_offset_bound. }
      have Hs0 : syn_sized (𝔄l !!ₗ i) by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_vbsize y) by rewrite syn_vbsize_sized.
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iDestruct (pctx_obgownb_in with "Fr") as %Hin.
      iDestruct (pctx_obgownb_umsep with "Fr") as %Hms.
      iExists tπh, bkh. cbn [pctx_hinv]. iFrame "H". iSplit; [|done]. iSplit; [done|]. iSplit; [done|].
      iExists γ, fbs, tπs. rewrite slty_vexcl_plug //. iFrame. iPureIntro.
      destruct Hpure as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8). rewrite slty_vexcl_plug // in H8. split_and!; try done.
      intros Hreg π r'' Hr''. destruct (pctx_hfits_valid K y ζm (fcode i ++ q) _ Hreg Hin Hsw Htm Hly') as (Hf & Hb & Hs).
      rewrite -Hpm in Hf Hs. rewrite (syn_vbsize_sized y) // in Hs.
      rewrite (prfn_bmask_plug K y ζm (fcode i ++ q) r r'') //. by rewrite Hlh Hs.
    - (* an opened node *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb].
      rewrite /= /opened_bnode. iIntros "[Tok H]".
      iDestruct (IH with "H") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. by iFrame.
    - (* a part seen as an array *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      cbn [ltype_obownb]. rewrite /asarray_bnode. iIntros "[[%Hk0 %Hes] Kid]".
      have Hlen : length x = ka.
      { rewrite -(length_arr_rfn ka x (pctx_rfn K (parray_set ka wa x) ζm (fcode 0 ++ q) r)) -Hes.
        apply length_arr_split. }
      iRevert "Kid". rewrite arr_rfn_len // arr_join_split;
        [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape]. iIntros "Kid".
      have Hy : syn_vbsize (𝔄:=arrayₛ ka Aa) (parray_set ka wa x) = (ka * syn_bsize Aa)%nat.
      { rewrite syn_vbsize_sized // syn_bsize_array //. }
      have Hly : ptr_valid_range l (syn_vbsize (𝔄:=arrayₛ ka Aa) (parray_set ka wa x)) by rewrite Hy -Hlen.
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. by iFrame.
    - (* the focused element of a slice *)
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_obgownb pctx_get] in Hpm |- *.
      cbn [ltype_obownb]. rewrite /sliceat_bnode /pat_nth /=.
      iIntros "([%Hp %Hk] & %tπs & %Htπ & E)". rewrite length_imap in Hk.
      iDestruct (elems_bnode_focus (px_len px 0) _ _ _ _ x w with "E") as (tπk Htk) "[Sibs Kid]"; [done|].
      have Hvx : syn_vbsize (𝔄:=sliceₛ 𝔄s) x = (length x * syn_bsize 𝔄s)%nat by done.
      have Hle : px_len px 0 * syn_bsize 𝔄s + syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s.
      { rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hk. }
      have Hly : ptr_valid_range (l +ₗ (px_len px 0 * syn_bsize 𝔄s)%nat) (syn_bsize 𝔄s).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite Hvx. done. }
      have Hs0 : syn_sized 𝔄s by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range (l +ₗ (px_len px 0 * syn_bsize 𝔄s)%nat) (syn_vbsize (nth (px_len px 0) x w))
        by rewrite syn_vbsize_sized.
      iDestruct (sibs_bown_len with "Sibs") as %Hsl; [by rewrite -Hvx|].
      iDestruct (IH with "Kid") as (tπh bkh) "(H & Fr & %Hlh)"; [done..|].
      iExists tπh, bkh. iFrame "H". iSplit; [|done]. iSplit; [iPureIntro; by split|].
      iExists tπs, tπk. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame.
  Qed.

  (** ** The bytes of the hole in the bytes of the root *)

  Lemma ins_self_step {A} o h (C T H: list A) :
    o + length C ≤ length T → list_inserts o C T = T →
    h + length H ≤ length C → list_inserts h H C = C →
    o + h + length H ≤ length T ∧ list_inserts (o + h) H T = T.
  Proof.
    intros Hc HT Hh HC. split; [lia|].
    rewrite -{2}HT -{1}HT -{2}HC. by rewrite list_inserts_nest.
  Qed.

  Lemma ins_change_step {A} o h (C T H': list A) :
    o + length C ≤ length T → list_inserts o C T = T → h + length H' ≤ length C →
    list_inserts o (list_inserts h H' C) T = list_inserts (o + h) H' T.
  Proof. intros Hc HT Hh. rewrite list_inserts_nest // HT //. Qed.

  (** The tree of a slice place at its element [k]: the elements before it, its tree and the
      elements after it. *)
  Lemma elems_tree_at (tπs: list (proph btree)) k tπk π :
    tπs !! k = Some tπk →
    elems_tree tπs π = bt_app (bt_concat ((λ tπ, tπ π) <$> take k tπs))
      (bt_app (tπk π) (bt_concat ((λ tπ, tπ π) <$> drop (S k) tπs))).
  Proof.
    intros Hk. rewrite /elems_tree -{1}(take_drop_middle tπs k tπk Hk) fmap_app fmap_cons
      bt_concat_app bt_concat_cons //.
  Qed.

  Lemma elems_tree_prefix_len (tπs: list (proph btree)) k tπk n π :
    tπs !! k = Some tπk →
    (∀ j tπj, j ≠ k → tπs !! j = Some tπj → length (bt_bytes (tπj π)) = n) →
    length (bt_bytes (bt_concat ((λ tπ, tπ π) <$> take k tπs))) = (k * n)%nat.
  Proof.
    intros Hk Hl. have Hlt : k < length tπs by eapply lookup_lt_Some.
    have E := elems_tree_len (take k tπs) n π. rewrite length_take_le in E; [|lia].
    apply E. intros j tπj Hj. apply lookup_take_Some in Hj as [Hj Hjk].
    apply (Hl j); [lia|done].
  Qed.

  (** The tree of a slice place with the tree of the element [k] replaced (of the same
      length). *)
  Lemma elems_tree_replace (tπs: list (proph btree)) k tπk tπk' n π :
    tπs !! k = Some tπk →
    (∀ j tπj, j ≠ k → tπs !! j = Some tπj → length (bt_bytes (tπj π)) = n) →
    length (bt_bytes (tπk' π)) = length (bt_bytes (tπk π)) →
    bt_bytes (elems_tree (<[k := tπk']> tπs) π) =
      list_inserts (k * n) (bt_bytes (tπk' π)) (bt_bytes (elems_tree tπs π)) ∧
    bt_marks (elems_tree (<[k := tπk']> tπs) π) =
      list_inserts (k * n) (bt_marks (tπk' π)) (bt_marks (elems_tree tπs π)).
  Proof.
    intros Hk Hl Hl'. have Hlt : k < length tπs by eapply lookup_lt_Some.
    have Hk' : <[k := tπk']> tπs !! k = Some tπk' by rewrite list_lookup_insert.
    rewrite (elems_tree_at _ _ _ _ Hk') (elems_tree_at _ _ _ _ Hk) take_insert // drop_insert_gt; [|lia].
    rewrite -(elems_tree_prefix_len tπs k tπk n π) //.
    set P := bt_concat ((λ tπ, tπ π) <$> take k tπs).
    set Sf := bt_concat ((λ tπ, tπ π) <$> drop (S k) tπs).
    have HlA : length (bt_bytes (bt_app (tπk' π) Sf)) = length (bt_bytes (bt_app (tπk π) Sf))
      by rewrite /bt_app /= !length_app Hl'.
    split.
    - rewrite (bt_app_replace_r P _ _ HlA) (bt_app_replace_l (tπk π) (tπk' π) Sf Hl').
      rewrite -{2}(Nat.add_0_r (length (bt_bytes P))).
      apply ins_change_step.
      + rewrite /bt_app /= !length_app. lia.
      + by rewrite -bt_app_replace_r.
      + rewrite /bt_app /= !length_app. lia.
    - rewrite (bt_app_mreplace_r P _ _ HlA) (bt_app_mreplace_l (tπk π) (tπk' π) Sf Hl').
      rewrite -{2}(Nat.add_0_r (length (bt_bytes P))).
      apply ins_change_step.
      + rewrite !length_bt_marks /bt_app /= !length_app. lia.
      + by rewrite -bt_app_mreplace_r.
      + rewrite !length_bt_marks /bt_app /= !length_app. lia.
  Qed.

  Lemma elems_tree_self (tπs: list (proph btree)) k tπk n π :
    tπs !! k = Some tπk →
    (∀ j tπj, j ≠ k → tπs !! j = Some tπj → length (bt_bytes (tπj π)) = n) →
    k * n + length (bt_bytes (tπk π)) ≤ length (bt_bytes (elems_tree tπs π)) ∧
    list_inserts (k * n) (bt_bytes (tπk π)) (bt_bytes (elems_tree tπs π)) = bt_bytes (elems_tree tπs π) ∧
    list_inserts (k * n) (bt_marks (tπk π)) (bt_marks (elems_tree tπs π)) = bt_marks (elems_tree tπs π).
  Proof.
    intros Hk Hl. destruct (elems_tree_replace tπs k tπk tπk n π) as [E1 E2]; [done..|].
    rewrite list_insert_id // in E1 E2. split_and!; [|by rewrite -E1|by rewrite -E2].
    rewrite (elems_tree_at _ _ _ _ Hk) -(elems_tree_prefix_len tπs k tπk n π) // /bt_app /= !length_app.
    lia.
  Qed.

  Lemma bt_bytes_fill offsets ts base : length (bt_bytes (bt_fill offsets ts base)) = length base.
  Proof. by rewrite /bt_fill /= length_fill_fields. Qed.

  (** The marks of the hole as seen from the root of a region ([bt_marks]): those of the hole,
      or none below an unfolded union (whose byte state has no marks, [union_cpins]). *)
  Fixpoint pctx_rmk {𝔅 𝔄} (K: pctx 𝔅 𝔄) (mk: list (option fbyte)) : list (option fbyte) :=
    match K with
    | PUnionF _ _ _ _ _ _ => replicate (length mk) None
    | GPField _ _ _ K _ | PSum _ _ _ _ K | POpened _ _ _ K | PConcatL K _ _ | PConcatR _ K _
    | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K | PSliceAt _ _ _ K => pctx_rmk K mk
    | _ => mk
    end.

  Lemma length_pctx_rmk {𝔅 𝔄} (K: pctx 𝔅 𝔄) mk : length (pctx_rmk K mk) = length mk.
  Proof. induction K; simpl; rewrite ?length_replicate //. Qed.

  (** In a region, the bytes of the root contain the bytes of the hole at its offset. *)
  Lemma pctx_obgown_self {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    ⌜pm = syn_pmeta (pctx_get K x)⌝ -∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ⌜pctx_in_region K → ∀ π, pctx_hole_offset K x + length (bt_bytes (tπh π)) ≤ length (bt_bytes (tπ π)) ∧
      list_inserts (pctx_hole_offset K x) (bt_bytes (tπh π)) (bt_bytes (tπ π)) = bt_bytes (tπ π)⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, v, m, x, q, r, tπh, d, l, tπ |- *;
      iIntros (Hpm); cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk] in Hpm |- *.
    - iIntros ([-> ->]). iPureIntro. intros _ π. split; [lia|]. by rewrite list_inserts_full.
    - rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hf & Fb & Fr & _)".
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. destruct (Hf π) as [Hf1 Hd].
      have Ho : struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! length ((λ tπ, tπ π) <$> tπsb) =
          Some (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
      { rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      have Hself := bt_fill_replace (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) ((λ tπ, tπ π) <$> tπsb)
        ((λ tπ, tπ π) <$> tπsa) (tπk π) (tπk π) _ (inr <$> bs) Ho eq_refl Hd.
      rewrite Htπ /struct_tree fmap_app /=.
      apply (ins_self_step _ _ (bt_bytes (tπk π))); [by rewrite bt_bytes_fill length_fmap|by rewrite -Hself|lia|done].
    - iIntros "_". by iPureIntro.
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpm' : pm = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpm.
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & Fr)".
      iDestruct (enum_rest_atb_ok with "Rest") as %Hok. destruct Hok as (Hb1 & _).
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. rewrite /psum_proj_or Hy Htπ -Hb1.
      have Eb : length (inr <$> b1 : list fbyte) = length b1 by apply length_fmap. rewrite -Eb.
      apply (ins_self_step _ _ (bt_bytes (tπ' π))); [rewrite /bt_mid /= !length_app; lia|by rewrite -bt_mid_replace|done|done].
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(_ & %tπ1 & %tπ2 & %Htπ & Fr & _)".
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. rewrite Htπ -(Nat.add_0_l (pctx_hole_offset K _)).
      apply (ins_self_step _ _ (bt_bytes (tπ1 π))); [rewrite /bt_app /= !length_app; lia|by rewrite -bt_app_replace_l|done|done].
    - iIntros "(_ & %tπ1 & %tπ2 & %Htπ & %Hl1 & _ & Fr)".
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. rewrite Htπ -(Hl1 π).
      apply (ins_self_step _ _ (bt_bytes (tπ2 π))); [rewrite /bt_app /= !length_app; lia|by rewrite -bt_app_replace_r|done|done].
    - iIntros "(%Hl & %tπ1 & %Htπ & Fr)".
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. rewrite Htπ /elems_tree /= app_nil_r. done.
    - iIntros "(_ & Fr & _)". by iApply (IH with "[//]").
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpm' : pm = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpm.
      iIntros "(_ & _ & %γ & %fbs & %tπs & %Hpure & _ & _ & _ & _ & Fr)".
      destruct Hpure as (Hlen & _ & Htp & _).
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2]. rewrite /union_get Hy. cbn [default].
      have Hvi := uf_pat_self os i.
      destruct (union_tpin_field _ _ _ _ _ _ π i Htp Hlen Hvi) as (Hli & Hins & _).
      have Hb := union_offset_bound UL 𝔄l i. destruct (Htp π) as [Hl0 _].
      apply (ins_self_step _ _ (bt_bytes (tπs i π))); [lia|done|done|done].
    - iIntros "(_ & Fr)". by iApply (IH with "[//]").
    - iIntros "(_ & Fr)". by iApply (IH with "[//]").
    - iIntros "(_ & %tπs & %tπk & %Htk & %Htπ & %Hsl & _ & Fr)".
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      destruct (IH' Hreg π) as [Hk1 Hk2].
      destruct (elems_tree_self tπs (px_len px 0) tπk (syn_bsize 𝔄s) π Htk (Hsl π)) as (Hs1 & Hs2 & _).
      rewrite Htπ. by apply (ins_self_step _ _ (bt_bytes (tπk π))).
  Qed.

  (** In a region, the marks of the root contain the marks of the hole at its offset. *)
  Lemma pctx_obgown_mself {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    ⌜pm = syn_pmeta (pctx_get K x)⌝ -∗
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l -∗
    ⌜pctx_in_region K → ∀ π,
      list_inserts (pctx_hole_offset K x) (pctx_rmk K (bt_marks (tπh π))) (bt_marks (tπ π)) = bt_marks (tπ π)⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, v, m, x, q, r, tπh, d, l, tπ |- *;
      iIntros (Hpm); cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk] in Hpm |- *.
    - iIntros "H". iDestruct "H" as %[-> ->]. iPureIntro. intros _ π. by rewrite list_inserts_full.
    - rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iIntros "H".
      iDestruct "H" as "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hf & Fb & Fr & _)".
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (pctx_obgown_self K with "[//] Fr") as %Hs. iDestruct (IH with "[//] Fr") as %IH'.
      iPureIntro. intros Hreg π.
      destruct (Hs Hreg π) as [Hk1 _]. destruct (Hf π) as [Hf1 Hd].
      have Ho : struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! length ((λ tπ, tπ π) <$> tπsb) =
          Some (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
      { rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      have Hself := bt_fill_mreplace (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) ((λ tπ, tπ π) <$> tπsb)
        ((λ tπ, tπ π) <$> tπsa) (tπk π) (tπk π) _ (inr <$> bs) Ho eq_refl Hd.
      rewrite Htπ /struct_tree fmap_app. with_strategy opaque [syn_pmeta] simpl.
      apply (ins_self_step _ _ (bt_marks (tπk π)));
        [rewrite !length_bt_marks bt_bytes_fill length_fmap; lia|by rewrite -Hself
        |rewrite length_pctx_rmk !length_bt_marks; exact Hk1|by apply IH'].
    - iIntros "_". by iPureIntro.
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpm' : pm = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpm.
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & Fr)".
      iDestruct (enum_rest_atb_ok with "Rest") as %Hok. destruct Hok as (Hb1 & _).
      iDestruct (pctx_obgown_self K with "[//] Fr") as %Hs. iDestruct (IH with "[//] Fr") as %IH'.
      iPureIntro. intros Hreg π.
      destruct (Hs Hreg π) as [Hk1 _]. rewrite /psum_proj_or Hy Htπ -Hb1.
      have Eb : length (inr <$> b1 : list fbyte) = length b1 by apply length_fmap. rewrite -Eb.
      apply (ins_self_step _ _ (bt_marks (tπ' π)));
        [rewrite /bt_mid !length_bt_marks /= !length_app; lia|by rewrite -bt_mid_mreplace
        |rewrite length_pctx_rmk !length_bt_marks; exact Hk1|by apply IH'].
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(_ & %tπ1 & %tπ2 & %Htπ & Fr & _)".
      iDestruct (pctx_obgown_self K with "[//] Fr") as %Hs. iDestruct (IH with "[//] Fr") as %IH'.
      iPureIntro. intros Hreg π.
      destruct (Hs Hreg π) as [Hk1 _]. rewrite Htπ -(Nat.add_0_l (pctx_hole_offset K _)).
      apply (ins_self_step _ _ (bt_marks (tπ1 π)));
        [rewrite /bt_app !length_bt_marks /= !length_app; lia|by rewrite -bt_app_mreplace_l
        |rewrite length_pctx_rmk !length_bt_marks; exact Hk1|by apply IH'].
    - iIntros "(_ & %tπ1 & %tπ2 & %Htπ & %Hl1 & _ & Fr)".
      iDestruct (pctx_obgown_self K with "[//] Fr") as %Hs. iDestruct (IH with "[//] Fr") as %IH'.
      iPureIntro. intros Hreg π.
      destruct (Hs Hreg π) as [Hk1 _]. rewrite Htπ -(Hl1 π).
      apply (ins_self_step _ _ (bt_marks (tπ2 π)));
        [rewrite /bt_app !length_bt_marks /= !length_app; lia|by rewrite -bt_app_mreplace_r
        |rewrite length_pctx_rmk !length_bt_marks; exact Hk1|by apply IH'].
    - iIntros "(%Hl & %tπ1 & %Htπ & Fr)".
      iDestruct (IH with "[//] Fr") as %IH'. iPureIntro. intros Hreg π.
      rewrite Htπ /elems_tree bt_marks_concat /= app_nil_r. by apply IH'.
    - iIntros "(_ & Fr & _)". by iApply (IH with "[//]").
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpm' : pm = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpm.
      iIntros "(_ & _ & %γ & %fbs & %tπs & %Hpure & _ & _ & _ & _ & Fr)".
      destruct Hpure as (_ & _ & _ & _ & [_ Hnm] & _).
      iPureIntro. intros Hreg π. rewrite (Hnm π) length_bt_marks. apply list_inserts_none_nones.
    - iIntros "(_ & Fr)". by iApply (IH with "[//]").
    - iIntros "(_ & Fr)". by iApply (IH with "[//]").
    - iIntros "(_ & %tπs & %tπk & %Htk & %Htπ & %Hsl & _ & Fr)".
      iDestruct (pctx_obgown_self K with "[//] Fr") as %Hs. iDestruct (IH with "[//] Fr") as %IH'.
      iPureIntro. intros Hreg π.
      destruct (Hs Hreg π) as [Hk1 _].
      destruct (elems_tree_self tπs (px_len px 0) tπk (syn_bsize 𝔄s) π Htk (Hsl π)) as (Hs1 & _ & Hs3).
      rewrite Htπ.
      apply (ins_self_step _ _ (bt_marks (tπk π)));
        [rewrite !length_bt_marks; lia|done|rewrite length_pctx_rmk !length_bt_marks; exact Hk1|by apply IH'].
  Qed.

  (** ** Helpers for the change of the hole *)

  Lemma pctx_rpmeta_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb pm :
    pctx_rpmeta K (pctx_bset K x o fb) pm = pctx_rpmeta K x pm.
  Proof.
    induction K in x |- *; simpl; try done.
    - destruct u; [|done]. by rewrite papp_sepr /= IHK.
    - by rewrite length_app pctx_bset_length -length_app take_drop.
    - by rewrite length_app pctx_bset_length -length_app take_drop.
    - by destruct x.
    - case_decide as Hl; [|done]. by rewrite /= length_array_to_list Hl.
    - by rewrite length_insert.
  Qed.

  (** Outside the region of the root (below a pointer), the mask does not depend on the hole. *)
  Lemma prfn_bmask_noreg {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) :
    pctx_in_region K = false → pctx_swf K → pctx_tpmok K → prfn_pmeta r' = prfn_pmeta r →
    ∀ n π, prfn_bmask (pctx_rfn K x ζm q r') n π = prfn_bmask (pctx_rfn K x ζm q r) n π.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in r, r', x, ζm, q |- *;
      intros Hreg Hsw Htp Hpm n π; simpl in Hreg, Hsw, Htp;
      try (match type of Htp with pctx_nend _ ∧ _ => destruct Htp as [_ Htp] end); try done.
    - (* a field *)
      destruct Htp as [Htl Htp].
      have E : prfn_pmeta (pctx_rfn (GPField L u lb K la) x ζm q r') =
          prfn_pmeta (pctx_rfn (GPField L u lb K la) x ζm q r).
      { rewrite (pctx_rfn_rpmeta (GPField L u lb K la) x ζm q r'); [|done|simpl; by split].
        rewrite (pctx_rfn_rpmeta (GPField L u lb K la) x ζm q r); [|done|simpl; by split]. by rewrite Hpm. }
      cbn [pctx_rfn] in E. cbn [pctx_rfn prfn_bmask]. rewrite E.
      rewrite !pmap_app /= !plist_to_list_app_cons.
      rewrite (fslot_rpmeta u K _ ζm _ r') // (fslot_rpmeta u K _ ζm _ r) // Hpm.
      by rewrite (IH _ _ _ r r').
    - (* a sum *)
      cbn [pctx_rfn]. destruct (psum_proj i x) as [y|]; [|done].
      rewrite !prfn_bmask_sum. by rewrite (IH _ _ _ r r').
    - (* left part of a slice *)
      destruct Hsw as (Hs & _ & Hsw). cbn [pctx_rfn].
      have IHa := IH (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r r' Hreg Hsw Htp Hpm.
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite E1 E1' in IHa.
      set es1 := prfn_list (pctx_rfn K (take (px_len px (length x)) x) _ _ r) in IHa L1 |- *.
      set es1' := prfn_list (pctx_rfn K (take (px_len px (length x)) x) _ _ r') in IHa L1' |- *.
      rewrite !prfn_bmask_slice (smask_app_l es1 es1'); [|by rewrite L1 L1'].
      rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_l //.
    - (* right part of a slice *)
      destruct Hsw as (_ & Hs & Hsw). cbn [pctx_rfn].
      have IHa := IH (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r r' Hreg Hsw Htp Hpm.
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite E1 E1' in IHa.
      set es2 := prfn_list (pctx_rfn K (drop (px_len px (length x)) x) _ _ r) in IHa L1 |- *.
      set es2' := prfn_list (pctx_rfn K (drop (px_len px (length x)) x) _ _ r') in IHa L1' |- *.
      rewrite !prfn_bmask_slice (smask_app_r _ es2 es2'); [|by rewrite L1 L1'].
      rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_r //.
    - (* the element of a slice of one element *)
      destruct x as [|x0 xs]; [done|]. cbn [pctx_rfn].
      rewrite !prfn_bmask_slice.
      rewrite /smask !imap_cons /= /fill_fields /= -!/(fill_fields _ _). by rewrite (IH _ _ _ r r').
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. cbn [pctx_rfn].
      have IHa := IH (array_to_list x) ζm (fcode 0 ++ q) r r' Hreg Hsw Htp Hpm.
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1. rewrite length_array_to_list in L1'.
      rewrite E1 E1' in IHa.
      set es := prfn_list (pctx_rfn K (array_to_list x) _ _ r) in IHa L1 |- *.
      set es' := prfn_list (pctx_rfn K (array_to_list x) _ _ r') in IHa L1' |- *.
      rewrite !prfn_bmask_array //. rewrite -!prfn_bmask_slice. apply IHa.
    - (* a union field *)
      cbn [pctx_rfn]. case_decide; [|done]. cbn [prfn_bmask snd].
      apply popt_fold_offset_ext_i. intros o b'. by rewrite (IH _ _ _ r r').
    - by apply IH.
    - (* a part seen as an array *)
      cbn [pctx_rfn]. have IHa := IH (parray_set ka wa x) ζm (fcode 0 ++ q) r r' Hreg Hsw Htp Hpm.
      rewrite /arr_rfn. case_decide; [|done]. rewrite !prfn_bmask_slice.
      set R1 := pctx_rfn K _ _ _ r'. set R0 := pctx_rfn K _ _ _ r.
      rewrite (smask_ext (arr_split R1)) (smask_ext (arr_split R0)) !length_arr_split
        !smask_arr_split /R1 /R0 IHa //.
    - (* the focused element of a slice *)
      cbn [pctx_rfn]. rewrite !prfn_bmask_slice.
      destruct (decide (px_len px 0 < length x)) as [Hk|Hk]; last first.
      { f_equal. apply imap_ext=> j y Hj. apply lookup_lt_Some in Hj.
        rewrite !decide_False //; intros ->; by apply Hk. }
      rewrite (smask_imap_at (λ j y, if decide (j = px_len px 0) then pctx_rfn K y ζm (fcode j ++ q) r
        else lty_rfn lt0 y ζm (fcode j ++ q)) _ x (px_len px 0) w) //; [|intros j ? Hj; by rewrite !decide_False].
      rewrite !decide_True // (IH _ _ _ r r') //. apply smask_insert_self.
      rewrite list_lookup_imap (nth_lookup_lt x _ w Hk) /= decide_True //.
  Qed.

  (** The plug law of the masks after a change of the hole. *)
  Lemma pctx_mplug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) x x' ζm q r r' pm n tπh tπh' :
    pctx_swf K →
    (∀ r'' n π, prfn_bmask (pctx_rfn K x' ζm q r'') n π = prfn_bmask (pctx_rfn K x ζm q r'') n π) →
    pctx_hole_offset K x' = pctx_hole_offset K x →
    prfn_pmeta r' = pm → (∀ π, length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π))) →
    pctx_mplug K x ζm q r pm n tπh → pctx_mplug K x' ζm q r' pm n tπh'.
  Proof.
    intros Hsw Hx Ho Hpm Hl Hm Hreg π r'' Hr''. rewrite !Hx Ho Hl.
    rewrite (Hm Hreg π r'') // (Hm Hreg π r') // list_inserts_twice //.
    by rewrite !length_prfn_bmask.
  Qed.

  (** ** The change of the hole

      The hole changes from [r] at the tree [tπh] to [r'] at the tree [tπh'], keeping the
      recorded bytes ([ob = None]: the new tree has the bytes of the old one, overlaid with the
      new byte prophecies, and every prophetic position of the old hole is prophetic in the new
      one) or writing the bytes [fb] into the records above the hole ([ob = Some fb]: the new
      tree has the bytes [fb], overlaid with the new byte prophecies). *)
  Definition pctx_xset {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (ob: option (list fbyte)) : ~~𝔄 :=
    match ob with Some fb => pctx_bset K x 0 fb | None => x end.

  Definition hole_ocond {𝔅} (ob: option (list fbyte)) (r r': prfn 𝔅) (tπh tπh': proph btree)
      : Prop :=
    match ob with
    | None => ∀ π, bt_bytes (tπh' π) =
          bover (prfn_bmask r' (length (bt_bytes (tπh π))) π) (bt_bytes (tπh π)) ∧
        bmask_incl (prfn_bmask r (length (bt_bytes (tπh π))) π)
          (prfn_bmask r' (length (bt_bytes (tπh π))) π)
    | Some fb => ∀ π, bt_bytes (tπh' π) = prfn_breg r' fb π ∧ length fb = length (bt_bytes (tπh π))
    end.

  Lemma hole_ocond_len {𝔅} ob (r r': prfn 𝔅) tπh tπh' :
    hole_ocond ob r r' tπh tπh' → ∀ π, length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π)).
  Proof.
    destruct ob as [fb|]; intros H π; destruct (H π) as [H1 H2]; rewrite H1;
      [by rewrite prfn_breg_length|by rewrite length_bover].
  Qed.

  Lemma xset_masks {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ob ζm q r n π : pctx_swf K →
    prfn_bmask (pctx_rfn K (pctx_xset K x ob) ζm q r) n π = prfn_bmask (pctx_rfn K x ζm q r) n π.
  Proof. intros Hsw. destruct ob; [by apply pctx_rfn_bset|done]. Qed.
  Lemma xset_hole_offset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ob : pctx_hole_offset K (pctx_xset K x ob) = pctx_hole_offset K x.
  Proof. destruct ob; [apply pctx_hole_offset_bset|done]. Qed.
  Lemma xset_rpmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ob pm :
    pctx_rpmeta K (pctx_xset K x ob) pm = pctx_rpmeta K x pm.
  Proof. destruct ob; [apply pctx_rpmeta_bset|done]. Qed.

  Lemma list_slice_inserts_self {A} h (H T: list A) :
    h + length H ≤ length T → list_inserts h H T = T → list_slice h (length H) T = H.
  Proof.
    intros Hl HT. rewrite -{1}HT. apply list_eq=> j. rewrite /list_slice.
    destruct (decide (j < length H)).
    - rewrite lookup_take // lookup_drop list_lookup_inserts; [|lia|lia]. f_equal. lia.
    - rewrite lookup_take_ge; [|lia]. symmetry. apply lookup_ge_None_2. lia.
  Qed.

  (** ** The records above a hole without byte prophecies

      The boxes and the unions above a hole whose refinement has no prophetic bytes record the
      bytes of the hole. *)
  Lemma bagree h (M: list (option fbyte)) (bs B T: list fbyte) :
    length M = length bs → T = bover M bs → h + length B ≤ length T → list_inserts h B T = T →
    (∀ j, h ≤ j < h + length B → M !! j = Some None) →
    list_inserts h B bs = bs.
  Proof.
    intros HM -> Hb Hs HN. rewrite length_bover in Hb. apply list_eq=> p. rewrite lookup_inserts_gen.
    destruct (decide (h ≤ p < h + length B)) as [Hp|Hp]; [|done].
    have Hp' : list_inserts h B (bover M bs) !! p = bover M bs !! p by rewrite Hs.
    rewrite lookup_inserts_gen length_bover decide_True // decide_True in Hp'; [|lia].
    rewrite decide_True; [|lia]. rewrite Hp' lookup_bover HN //. by destruct (bs !! p).
  Qed.

  Lemma union_merge_at_nest chs rc a o (B fb: list fbyte) :
    length rc ≤ length chs → o + length fb ≤ length B →
    union_merge_at chs (union_merge_at chs rc a B) (a + o) fb =
      union_merge_at chs rc a (list_inserts o fb B).
  Proof.
    intros Hl Hb. rewrite (union_merge_at_chunks_map chs rc a B Hl).
    rewrite union_merge_at_chunks_map; [|by rewrite length_chunks_map].
    rewrite (union_merge_at_chunks_map chs rc a _ Hl) chunks_map_compose.
    apply chunks_map_ext=> k ch c j b _ _ _. set p := ch.1 + j.
    rewrite /mf_at length_inserts lookup_inserts_gen.
    destruct (decide (a + o ≤ p < a + o + length fb)) as [H1|H1].
    - rewrite decide_True; [|lia]. rewrite decide_True; [|lia]. rewrite decide_True; [|lia].
      replace (p - (a + o)) with (p - a - o) by lia.
      rewrite decide_True; [|lia]. destruct (fb !! (p - a - o)) eqn:E; [done|]. apply lookup_ge_None_1 in E. lia.
    - destruct (decide (a ≤ p < a + length B)) as [H2|H2]; [|done].
      rewrite decide_False; [|lia]. done.
  Qed.

  Lemma pctx_obgown_agree {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh tπ
      d g tid l B :
    prfn_pmeta r = pm → prfn_pmeta r = syn_pmeta (pctx_get K x) → (∀ k π, prfn_bmask r k π = replicate k None) → (∀ π, bt_bytes (tπh π) = B) →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_bset K x 0 B = x ∧ (∀ o' fb, o' + length fb ≤ length B →
      pctx_bset K x o' fb = pctx_bset K x 0 (list_inserts o' fb B)) ∧
      ∀ fb'', pctx_bget K (length B) x = Some fb'' → fb'' = B⌝.
  Proof.
    intros Hpm Hpx Hnm HB.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, v, m, x, q, r, tπh, d, l, tπ, Hpm, Hpx, Hnm, HB |- *;
      cbn [pctx_obgownb pctx_bset pctx_bget].
    - by iIntros "_".
    - iIntros "(%tπsb & %tπk & %tπsa & %bs & _ & _ & _ & Fr & _)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. have -> : phd (psepr x) -:: ptl (psepr x) = psepr x by destruct (psepr x).
        apply psep_app.
      + intros o' fb Hb. by rewrite Hins.
      + done.
    - destruct x as [[l' bs] x']. cbn [fst snd].
      iIntros "(%tπ' & _ & _ & _ & _ & _ & %Hpin & _ & %Hmp & Fr)".
      iDestruct (pctx_obgown_self K with "[%] Fr") as %Hself; [rewrite -Hpm; first [exact Hpx|exact Hpy]|].
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro.
      have Hbs : pctx_in_region K → list_inserts (pctx_hole_offset K x') B bs = bs.
      { intros Hreg. set π := @inhabitant _ proph_asn_inhabited.
        destruct (Hself Hreg π) as [Hs1 Hs2]. rewrite HB in Hs1 Hs2.
        set M := prfn_bmask (pctx_rfn K x' ζm (false :: q) r) (length bs) π.
        have HM : list_inserts (pctx_hole_offset K x') (replicate (length B) None) M = M.
        { rewrite /M -(HB π) -(Hnm _ π) -(Hmp Hreg π r) //. }
        apply (bagree _ M bs B (bt_bytes (tπ' π))); [by rewrite length_prfn_bmask|by rewrite Hpin|done|done|].
        intros j Hj. have HlM : length M = length bs by rewrite length_prfn_bmask.
        have Hlt : length (bt_bytes (tπ' π)) = length bs by rewrite Hpin prfn_breg_length.
        rewrite -HM lookup_inserts_gen decide_True; [|by rewrite length_replicate].
        rewrite decide_True; [|lia]. apply lookup_replicate. split; [done|lia]. }
      split_and!.
      + rewrite Hag. destruct (pctx_in_region K) eqn:Hreg; [|done].
        rewrite Nat.add_0_r Hbs //.
      + intros o' fb Hb. rewrite Hins //. destruct (pctx_in_region K) eqn:Hreg; [|done].
        rewrite Nat.add_0_r list_inserts_nest // Hbs //.
      + intros fb''. destruct (pctx_in_region K) eqn:Hreg; [|apply Hget].
        intros [= <-]. apply list_slice_inserts_self; [|by apply Hbs].
        set π := @inhabitant _ proph_asn_inhabited. destruct (Hself I π) as [Hs1 _].
        rewrite HB Hpin prfn_breg_length in Hs1. done.
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpx.
      iIntros "(%b1 & %b2 & %tπ' & _ & _ & Fr)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. by rewrite (psum_proj_Some _ _ _ Hy).
      + intros o' fb Hb. by rewrite Hins.
      + intros fb'' Hg. apply Hget. by rewrite -Hg (psum_proj_Some _ _ _ Hy) psum_proj_or_pinj.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - iIntros "(_ & %tπ1 & %tπ2 & _ & Fr & _)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. apply take_drop.
      + intros o' fb Hb. by rewrite Hins.
      + done.
    - iIntros "(_ & %tπ1 & %tπ2 & _ & _ & _ & Fr)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. apply take_drop.
      + intros o' fb Hb. by rewrite Hins.
      + done.
    - iIntros "(%Hl & %tπ1 & _ & Fr)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro.
      destruct x as [|x xs]; [done|]. simpl in Hag, Hins, Hget |- *. split_and!.
      + rewrite Hag. destruct xs; [done|simpl in Hl; lia].
      + intros o' fb Hb. by rewrite Hins.
      + done.
    - iIntros "(_ & Fr & _)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. apply parray_set_to_list.
      + intros o' fb Hb. by rewrite Hins.
      + done.
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpx.
      iIntros "(_ & _ & %γ & %fbs & %tπs & %Hpure & _ & _ & _ & _ & Fr)".
      destruct Hpure as (Hlen & _ & Htp & _ & [Hcp _] & _ & Hms & Hmp & _).
      iDestruct (pctx_obgown_self K with "[%] Fr") as %Hself; [rewrite -Hpm; first [exact Hpx|exact Hpy]|].
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro.
      destruct x as [rc s]. cbn [fst snd] in *.
      set π := @inhabitant _ proph_asn_inhabited.
      have Hcpπ := Hcp π. rewrite /union_fchunks prfn_uchunks_map in Hcpπ.
      have Hlrc : length rc ≤ length (union_chs UL 𝔄l) by rewrite (proj1 (fchunks_shape _ _ _ _ Hcpπ)).
      have Hrc : pctx_in_region K →
        union_merge_at (union_chs UL 𝔄l) rc (union_offset UL 𝔄l i + pctx_hole_offset K y) B = rc.
      { intros Hreg. destruct (Hself Hreg π) as [Hs1 Hs2]. rewrite HB in Hs1 Hs2.
        destruct (union_tpin_field _ _ _ _ _ _ π i Htp Hlen (uf_pat_self os i)) as (Hli & _ & Hfi).
        set Mf := prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π.
        have HM : list_inserts (pctx_hole_offset K y) (replicate (length B) None) Mf = Mf.
        { rewrite /Mf -(HB π) -(Hnm _ π) -(Hmp Hreg π r) //. }
        apply (union_merge_at_self _ _ _ _ _ _ Hcpπ).
        - intros p b Hp. apply popt_fold_uf_at_none. intros j a Ha Hoj.
          change (nth (fin_to_nat j) (union_offsets UL 𝔄l) 0) with (union_offset UL 𝔄l j) in Hoj |- *.
          destruct (decide (j = i)) as [->|Hji].
          + rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))) in Ha. injection Ha as <-.
            change (prfn_bmask (pctx_rfn K y ζm (false :: replicate i true ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π)
              with Mf.
            rewrite -HM lookup_inserts_gen decide_True; [|rewrite length_replicate; lia].
            rewrite decide_True; [|rewrite /Mf length_prfn_bmask -Hli; lia].
            rewrite lookup_replicate_2 //. lia.
          + rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Ha.
            replace p with (union_offset UL 𝔄l j + (p - union_offset UL 𝔄l j)) in Hp by lia.
            apply (Hms i j a); [done| |by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅)))|lia].
            rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
        - intros p Hp Hlt. rewrite -(Hfi p); [|lia].
          rewrite -Hs2 lookup_inserts_gen decide_True; [|lia]. rewrite decide_True; [|lia].
          f_equal. lia. }
      split_and!.
      + rewrite Hag -Hy pset_lookup_id. destruct (pctx_in_region K) eqn:Hreg; [|done].
        rewrite Nat.add_0_r Hrc //.
      + intros o' fb Hb. rewrite Hins //. destruct (pctx_in_region K) eqn:Hreg; [|done].
        rewrite Nat.add_0_r -union_merge_at_nest // Hrc // Nat.add_assoc //.
      + intros fb'' Hg. apply Hget. by rewrite -Hg (union_get_Some i (rc, s) y w Hy).
    - iIntros "(_ & Fr)". by iApply IH.
    - iIntros "([%Hl %Hk0] & Fr)". iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro.
      split_and!.
      + rewrite decide_True // Hag array_to_list_parray parray_to_list_set //.
      + intros o' fb Hb. rewrite !decide_True //. by rewrite Hins.
      + done.
    - iIntros "([_ %Hk] & %tπs & %tπk & _ & _ & _ & _ & Fr)".
      iDestruct (IH with "Fr") as %(Hag & Hins & Hget); [done..|]. iPureIntro. split_and!.
      + rewrite Hag. by apply list_insert_nth_id.
      + intros o' fb Hb. by rewrite Hins.
      + done.
  Qed.


  (** The condition on the marks of the new hole ([hole_rpin_at]). *)
  Definition hole_rpin {𝔅} (ob: option (list fbyte)) (r: prfn 𝔅) (tπh tπh': proph btree) : Prop :=
    ∀ π, hole_rpin_at ob (prfn_bmask r (length (bt_bytes (tπh π))) π) (bt_marks (tπh π))
      (bt_marks (tπh' π)) (bt_bytes (tπh π)).

  (** The marks of the new root tree: those of the old one with the marks of the new hole at
      its offset in a region ([pctx_rmk]); otherwise unchanged. *)
  Definition pctx_rmarks {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) (tπh' tπ tπ': proph btree) : Prop :=
    ∀ π, bt_marks (tπ' π) = if pctx_in_region K then
      list_inserts (pctx_hole_offset K x) (pctx_rmk K (bt_marks (tπh' π))) (bt_marks (tπ π))
    else bt_marks (tπ π).

  Lemma pctx_rmk_rpin {𝔅 𝔄} (K: pctx 𝔅 𝔄) ob M mk mk' B :
    hole_rpin_at ob M mk mk' B → hole_rpin_at ob M (pctx_rmk K mk) (pctx_rmk K mk') B.
  Proof.
    induction K; simpl; try done. intros _.
    destruct ob; [apply bmark_ok_none|apply rmarks_keep_none].
  Qed.

  (** The pins of a box whose region (root tree [tπ'], recorded bytes [bs]) changes at the hole
      of [K] ([hole_ocond], [hole_rpin]; [tπ''] the new root tree): the new root tree is pinned
      to the new recorded bytes [bs']. *)
  Lemma bpins_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) (y: ~~𝔄) ζm q0 pm bs bs' ob (r r': prfn 𝔅)
      tπh tπh' tπ' tπ'' :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = pm → prfn_pmeta r' = pm →
    hole_ocond ob r r' tπh tπh' → hole_rpin ob r tπh tπh' →
    (∀ π, bt_bytes (tπ' π) = prfn_breg (pctx_rfn K y ζm q0 r) bs π) →
    (∀ π, bmark_ok (bt_marks (tπ' π)) bs) →
    pctx_mplug K y ζm q0 r pm (length bs) tπh →
    (pctx_in_region K → ∀ π, pctx_hole_offset K y + length (bt_bytes (tπh π)) ≤ length (bt_bytes (tπ' π)) ∧
      list_inserts (pctx_hole_offset K y) (bt_bytes (tπh π)) (bt_bytes (tπ' π)) = bt_bytes (tπ' π)) →
    (pctx_in_region K → ∀ π,
      list_inserts (pctx_hole_offset K y) (pctx_rmk K (bt_marks (tπh π))) (bt_marks (tπ' π)) = bt_marks (tπ' π)) →
    (∀ π, bt_bytes (tπ'' π) = if pctx_in_region K then
        list_inserts (pctx_hole_offset K y) (bt_bytes (tπh' π)) (bt_bytes (tπ' π)) else bt_bytes (tπ' π)) →
    (∀ π, bt_marks (tπ'' π) = if pctx_in_region K then
        list_inserts (pctx_hole_offset K y) (pctx_rmk K (bt_marks (tπh' π))) (bt_marks (tπ' π))
      else bt_marks (tπ' π)) →
    bs' = (if pctx_in_region K then
        (match ob with Some fb => list_inserts (pctx_hole_offset K y) fb bs | None => bs end) else bs) →
    (∀ π, bt_bytes (tπ'' π) = prfn_breg (pctx_rfn K (pctx_xset K y ob) ζm q0 r') bs' π) ∧
    (∀ π, bmark_ok (bt_marks (tπ'' π)) bs') ∧
    pctx_mplug K (pctx_xset K y ob) ζm q0 r' pm (length bs') tπh'.
  Proof.
    intros Hsw Htm Hpr Hpr' Hc Hrp Hpin Hpin2 Hmp Hself Hmself Hk Hkm Ex3.
    have Hl := hole_ocond_len _ _ _ _ _ Hc.
    have Hbs' : length bs' = length bs.
    { rewrite Ex3. destruct (pctx_in_region K), ob; rewrite ?length_inserts //. }
      have Hlt0 : ∀ π, length (bt_bytes (tπ' π)) = length bs by intros π; rewrite Hpin prfn_breg_length.
      split; last split.
      2: { intros π. rewrite (Hkm π) Ex3. destruct (pctx_in_region K) eqn:Hreg; [|apply Hpin2].
        destruct (Hself I π) as [Hs1 Hs2].
        apply (bmark_change (pctx_hole_offset K y) ob bs (bt_bytes (tπ' π))
          (prfn_bmask (pctx_rfn K y ζm q0 r) (length bs) π) (bt_marks (tπ' π))
          (bt_bytes (tπh π)) (prfn_bmask r (length (bt_bytes (tπh π))) π) (pctx_rmk K (bt_marks (tπh π)))
          (pctx_rmk K (bt_marks (tπh' π)))).
        - by rewrite (Hpin π).
        - apply Hpin2.
        - by rewrite length_prfn_bmask.
        - by rewrite length_bt_marks Hlt0.
        - rewrite -(Hlt0 π). lia.
        - done.
        - by rewrite -(Hmp (Is_true_eq_left _ Hreg) π r).
        - by apply Hmself.
        - by rewrite length_prfn_bmask.
        - by rewrite length_pctx_rmk length_bt_marks.
        - by rewrite length_pctx_rmk length_bt_marks Hl.
        - intros fb' Hfb'. destruct ob as [fb|]; [|done]. injection Hfb' as <-. by destruct (Hc π).
        - apply pctx_rmk_rpin, Hrp. }
      2: { rewrite Hbs'. eapply pctx_mplug_change; [done| |apply xset_hole_offset|done|done|done].
        intros. apply xset_masks; done. }
      intros π. rewrite /prfn_breg xset_masks // Hbs' (Hk π).
      have Hlt' : length (bt_bytes (tπ' π)) = length bs by rewrite Hpin prfn_breg_length.
      destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2].
        rewrite (Hmp (Is_true_eq_left _ Hreg) π r') // (Hpin π) /prfn_breg.
        rewrite (Hpin π) in Hs1 Hs2. rewrite /prfn_breg in Hs1 Hs2.
        set M := prfn_bmask (pctx_rfn K y ζm q0 r) (length bs) π.
        have HMh : list_inserts (pctx_hole_offset K y) (prfn_bmask r (length (bt_bytes (tπh π))) π) M = M.
        { rewrite /M -(Hmp (Is_true_eq_left _ Hreg) π r) //. }
        rewrite Ex3. destruct ob as [fb|]; simpl in Hc.
        * destruct (Hc π) as [Hh Hfb]. rewrite Hh /prfn_breg -Hfb.
          apply bpin_write; [by rewrite length_prfn_bmask|by rewrite length_prfn_bmask|].
          rewrite length_bover in Hs1. lia.
        * destruct (Hc π) as [Hh Hinc]. rewrite Hh.
          set Mh := prfn_bmask r (length (bt_bytes (tπh π))) π.
          set Mh' := prfn_bmask r' (length (bt_bytes (tπh π))) π.
          have HlMh : length Mh = length (bt_bytes (tπh π)) by apply length_prfn_bmask.
          rewrite -(bpin_keep (pctx_hole_offset K y) M Mh Mh' bs);
            [|by rewrite length_prfn_bmask|rewrite HlMh; rewrite length_bover in Hs1; lia
             |by rewrite !length_prfn_bmask|done|done].
          rewrite HlMh (list_slice_inserts_self _ _ _ Hs1 Hs2). done.
      + rewrite (Hpin π) /prfn_breg Ex3. rewrite (prfn_bmask_noreg K y ζm q0 r r') //. by rewrite Hpr Hpr'.
  Qed.

  Lemma pctx_obgown_ochange {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxSwf K} bk n pm m x ζm q
      (r r': prfn 𝔅) tπh tπh' Xh bkh tπ d g tid l ob :
    PctxUExcl K →
    prfn_pmeta r = pm → prfn_pmeta r' = pm → pm = syn_pmeta (pctx_get K x) →
    hole_ocond ob r r' tπh tπh' → hole_rpin ob r tπh tπh' →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ∃ tπ', pctx_obgownb bk o v iv K n pm m (pctx_xset K x ob) ζm q r' tπh' Xh bkh tπ' d g tid l ∗
      ⌜∀ π, bt_bytes (tπ' π) = if pctx_in_region K then
          list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π))
        else bt_bytes (tπ π)⌝ ∗ ⌜pctx_rmarks K x tπh' tπ tπ'⌝.
  Proof.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. rewrite /pctx_rmarks.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, Hsw, Htm, v, m, x, q, r, r', tπh, tπh', d, l, tπ |- *;
      intros Hux Hpr Hpr' Hpx Hc Hrp; have Hl := hole_ocond_len _ _ _ _ _ Hc; rewrite /PctxUExcl /= in Hux; simpl in Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end).
    - iIntros ([-> ->]). iExists tπh'. iSplit; [done|]. iSplit; iPureIntro; intros π; simpl;
        rewrite list_inserts_full //. by rewrite !length_bt_marks Hl.
    - (* a field *)
      destruct Htm as [Htp Htm]. set y := phd (psepr x).
      have Ex : pctx_xset (GPField L u lb K la) x ob = papp (Xl:=𝔄lb) (Yl:=𝔄f :: 𝔄la) (psepl x) (pctx_xset K y ob -:: ptl (psepr x)).
      { destruct ob; [done|]. simpl. rewrite /y. destruct (psepr x) as [y0 xa] eqn:E.
        by rewrite -E psep_app. }
      cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hf & Fb & Kf & Fa & P)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (IH with "Kf") as (tπk') "(Kf & %Hk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπk' π)) = length (bt_bytes (tπk π)).
      { intros π. rewrite Hk. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      iExists (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs).
      cbn [pctx_obgownb]. rewrite (xset_rpmeta (GPField L u lb K la)) (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      rewrite Ex papp_sepl papp_sepr. with_strategy opaque [syn_pmeta] simpl.
      have Ho : ∀ π, struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! length ((λ tπ, tπ π) <$> tπsb) =
          Some (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
      { intros π. rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      iSplitL.
      { iExists tπsb, tπk', tπsa, bs. iFrame. iPureIntro. split; [done|]. intros π.
        destruct (Hf π) as [Hf1 Hd]. rewrite Hlk. split; [done|].
        intros j o' t Hj Hoj Ht. rewrite Hlk. by apply (Hd j o' t). }
      iSplit; last first.
      { iPureIntro. intros π. destruct (Hf π) as [Hf1 Hd].
        set T := bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk :: tπsa) bs π).
        have Hrep : bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) =
            list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_marks (tπk' π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_mreplace. }
        have Hid : T = list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_marks (tπk π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_mreplace. }
        have HT : bt_marks (tπ π) = T by rewrite Htπ.
        have HlT : length T = length bs by rewrite /T length_bt_marks /struct_tree bt_bytes_fill length_fmap.
        match goal with |- _ = ?R =>
          change (bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) = R) end.
        rewrite HT Hrep (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2]. fold y.
          apply ins_change_step; [rewrite length_bt_marks HlT; lia|by rewrite -Hid|rewrite length_pctx_rmk !length_bt_marks Hl /y; lia].
        + by rewrite -Hid. }
      iPureIntro. intros π. destruct (Hf π) as [Hf1 Hd].
      set T := bt_bytes (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk :: tπsa) bs π).
      have Hrep : bt_bytes (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) =
          list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_bytes (tπk' π)) T.
      { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_replace. }
      have Hid : T = list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_bytes (tπk π)) T.
      { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_replace. }
      have HT : bt_bytes (tπ π) = T by rewrite Htπ.
      match goal with |- _ = ?R =>
        change (bt_bytes (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) = R) end.
      rewrite HT Hrep (Hk π).
      cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2]. fold y.
        apply ins_change_step; [rewrite /T /struct_tree length_fill_fields length_fmap; exact Hf1|by rewrite -Hid|rewrite Hl /y; lia].
      + by rewrite -Hid.
    - (* an owned pointer *)
      destruct x as [[l' bs] y].
      have Ex1 : (pctx_xset (POwn n' K) ((l', bs), y) ob).1.1 = l' by destruct ob.
      have Ex2 : (pctx_xset (POwn n' K) ((l', bs), y) ob).2 = pctx_xset K y ob by destruct ob.
      set bs' := (pctx_xset (POwn n' K) ((l', bs), y) ob).1.2.
      have Ex3 : bs' = if pctx_in_region K then
          (match ob with Some fb => list_inserts (pctx_hole_offset K y) fb bs | None => bs end) else bs.
      { rewrite /bs'. destruct ob; simpl; [by rewrite Nat.add_0_r|by destruct (pctx_in_region K)]. }
      have Hbs' : length bs' = length bs.
      { rewrite Ex3. destruct (pctx_in_region K), ob; rewrite ?length_inserts //. }
      cbn [pctx_obgownb]. rewrite Ex1 Ex2 -/bs' xset_rpmeta. cbn [fst snd].
      iIntros "(%tπ' & Pt & %Hok & #Vp & Fr & %Hd & %Hpin & %Hpin2 & %Hmp & Kf)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (pctx_obgown_mself K with "[//] Kf") as %Hmself.
      iDestruct (IH with "Kf") as (tπ'') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ. iSplitL; [|iSplit; iPureIntro; intros π; done].
      iExists tπ''. iFrame "Pt Fr Kf Vp". iPureIntro. split; [done|]. split; [done|].
      by apply (bpins_change K y ζm (false :: q) pm bs bs' ob r r' tπh tπh' tπ' tπ'').
    - (* a sum *)
      have Ex : ∀ y, psum_proj i x = Some y →
          psum_proj i (pctx_xset (PSum EL tyl i w K) x ob) = Some (pctx_xset K y ob).
      { intros y Hy. destruct ob; simpl; [by rewrite Hy psum_proj_pinj|done]. }
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk]. rewrite /psum_proj_or.
      destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[]"]. rewrite (Ex y eq_refl).
      have Hpy : pm = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpx.
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & Kf)".
      iDestruct (enum_rest_atb_ok with "Rest") as %Hok. have Hb1 := proj1 Hok.
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ'') "(Kf & %Hk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπ'' π)) = length (bt_bytes (tπ' π)).
      { intros π. rewrite Hk. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      iExists (λ π, bt_mid (inr <$> b1) (tπ'' π) (inr <$> b2)). iSplitL.
      { iExists b1, b2, tπ''. iFrame "Kf Rest". iPureIntro. done. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_mid_mreplace _ _ _ _ (Hlk π)) (Hkm π).
        have Eb : length (inr <$> b1 : list fbyte) = length b1 by apply length_fmap.
        destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2]. rewrite -Hb1 -Eb.
          apply ins_change_step; [rewrite !length_bt_marks /= !length_app; lia
            |by rewrite -bt_mid_mreplace|rewrite length_pctx_rmk !length_bt_marks Hl; lia].
        + by rewrite -bt_mid_mreplace. }
      iPureIntro. intros π. cbv beta. rewrite Htπ (bt_mid_replace _ _ _ _ (Hlk π)) (Hk π).
      have Eb : length (inr <$> b1 : list fbyte) = length b1 by apply length_fmap.
      destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2]. rewrite -Hb1 -Eb.
        apply ins_change_step; [rewrite /bt_mid /= !length_app; lia|by rewrite -bt_mid_replace|rewrite Hl; lia].
      + by rewrite -bt_mid_replace.
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - (* the left part of a slice *)
      destruct Hsw as (Hs & Hsh & Hsw').
      have Ex1 : take (px_len px (length x)) (pctx_xset (PConcatL K r0 px) x ob) = pctx_xset K (take (px_len px (length x)) x) ob.
      { destruct ob; [apply take_concat_bset|done]. }
      have Ex2 : drop (px_len px (length x)) (pctx_xset (PConcatL K r0 px) x ob) = drop (px_len px (length x)) x.
      { destruct ob; [apply drop_concat_bset_l|done]. }
      have Ex3 : length (pctx_xset (PConcatL K r0 px) x ob) = length x.
      { destruct ob; [|done]. simpl. by rewrite length_app pctx_bset_length -length_app take_drop. }
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk]. rewrite Ex3 Ex1 Ex2.
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & Kf & R)]".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ1') "(Kf & %Hk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπ1' π)) = length (bt_bytes (tπ1 π)).
      { intros π. rewrite Hk. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      iExists (λ π, bt_app (tπ1' π) (tπ2 π)). iSplitL.
      { iSplit; [done|]. iExists tπ1', tπ2. by iFrame. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_mreplace_l _ _ _ (Hlk π)) (Hkm π).
        destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2].
          rewrite (ins_change_step 0 _ (bt_marks (tπ1 π))); [done|rewrite !length_bt_marks /= ?length_app; lia
            |by rewrite -bt_app_mreplace_l|rewrite length_pctx_rmk !length_bt_marks Hl; lia].
        + by rewrite -bt_app_mreplace_l. }
      iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_replace_l _ _ _ (Hlk π)) (Hk π).
      destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2].
        rewrite (ins_change_step 0 _ (bt_bytes (tπ1 π))); [done|rewrite /bt_app /= length_app; lia
          |by rewrite -bt_app_replace_l|rewrite Hl; lia].
      + by rewrite -bt_app_replace_l.
    - (* the right part of a slice *)
      destruct Hsw as (Hsh & Hs & Hsw').
      have Ex1 : take (px_len px (length x)) (pctx_xset (PConcatR l0 K px) x ob) = take (px_len px (length x)) x.
      { destruct ob; [apply take_concat_bset_r|done]. }
      have Ex2 : drop (px_len px (length x)) (pctx_xset (PConcatR l0 K px) x ob) = pctx_xset K (drop (px_len px (length x)) x) ob.
      { destruct ob; [apply drop_concat_bset|done]. }
      have Ex3 : length (pctx_xset (PConcatR l0 K px) x ob) = length x.
      { destruct ob; [|done]. simpl. by rewrite length_app pctx_bset_length -length_app take_drop. }
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk]. rewrite Ex3 Ex1 Ex2.
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & %Hl1 & L & Kf)]".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ2') "(Kf & %Hk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπ2' π)) = length (bt_bytes (tπ2 π)).
      { intros π. rewrite Hk. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      iExists (λ π, bt_app (tπ1 π) (tπ2' π)). iSplitL.
      { iSplit; [done|]. iExists tπ1, tπ2'. by iFrame. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_mreplace_r _ _ _ (Hlk π)) (Hkm π).
        destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2]. rewrite -(Hl1 π).
          apply ins_change_step; [rewrite !length_bt_marks /= ?length_app; lia
            |by rewrite -bt_app_mreplace_r|rewrite length_pctx_rmk !length_bt_marks Hl; lia].
        + by rewrite -bt_app_mreplace_r. }
      iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_replace_r _ _ _ (Hlk π)) (Hk π).
      destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2]. rewrite -(Hl1 π).
        apply ins_change_step; [rewrite /bt_app /= length_app; lia|by rewrite -bt_app_replace_r|rewrite Hl; lia].
      + by rewrite -bt_app_replace_r.
    - (* the element of a slice of one element *)
      destruct x as [|x0 [|x1 xs]]; [by iIntros "[% _]"| |by iIntros "[% _]"].
      have Ex : pctx_xset (PElem w K) [x0] ob = [pctx_xset K x0 ob] by destruct ob.
      rewrite Ex. cbn [pctx_obgown pctx_in_region pctx_hole_offset hd].
      iIntros "[_ (%tπ1 & %Htπ & Kf)]".
      iDestruct (IH with "Kf") as (tπ1') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (λ π, elems_tree [tπ1'] π). iSplitL.
      { iSplit; [done|]. iExists tπ1'. by iFrame. }
      iSplit; iPureIntro; intros π; cbv beta.
      + rewrite Htπ /elems_tree /= !app_nil_r (Hk π). done.
      + rewrite Htπ /elems_tree !bt_marks_concat /= !app_nil_r (Hkm π). done.
    - (* the slice place of an array *)
      have Ex : array_to_list (pctx_xset (PAsSlice na ty K) x ob) = pctx_xset K (array_to_list x) ob.
      { destruct ob; [|done]. simpl.
        by rewrite array_to_list_parray parray_to_list_set ?pctx_bset_length ?length_array_to_list. }
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk]. rewrite Ex.
      iIntros "(%Hs' & Kf & P)". destruct Hsw as [_ Hsw'].
      iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Kf P". iSplit; [done|]. iSplit; iPureIntro; done.
    - (* a union *)
      apply andb_True in Hux as [Hux1 Hux].
      have Ex : ∀ y, x.2 -!! i = Some y →
          (pctx_xset (PUnionF UL tyl os i w K) x ob).2 -!! i = Some (pctx_xset K y ob).
      { intros y Hy. destruct ob; simpl; [rewrite Hy /=; apply (pset_lookup (F:=λ 𝔄, option (~~𝔄)))|done]. }
      have Ex1 : ∀ y, x.2 -!! i = Some y → (pctx_xset (PUnionF UL tyl os i w K) x ob).1 =
          if pctx_in_region K then (match ob with Some fb =>
            union_merge_at (union_chs UL 𝔄l) x.1 (union_offset UL 𝔄l i + pctx_hole_offset K y) fb | None => x.1 end)
          else x.1.
      { intros y Hy. destruct ob; simpl; [rewrite Hy /= Nat.add_0_r; done|by destruct (pctx_in_region K)]. }
      have Ex2 : ∀ y, x.2 -!! i = Some y → ∀ j, j ≠ i →
          (pctx_xset (PUnionF UL tyl os i w K) x ob).2 -!! j = x.2 -!! j.
      { intros y Hy j Hj. destruct ob; simpl; [rewrite Hy /=; by apply (pset_lookup_ne (F:=λ 𝔄, option (~~𝔄)))|done]. }
      have Ers : ∀ y, x.2 -!! i = Some y → ∀ a,
          pset (uentries_rfn os ζm q (pctx_xset (PUnionF UL tyl os i w K) x ob).2) i (Some a) =
          pset (uentries_rfn os ζm q x.2) i (Some a).
      { intros y Hy a. destruct ob; simpl; [rewrite Hy /=; apply uentries_rfn_pset|done]. }
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk]. rewrite /union_get.
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "[]"]. rewrite (Ex y eq_refl) (Ers y eq_refl).
      have Euf : uf_vexcl os i K (pctx_xset (PUnionF UL tyl os i w K) x ob).2 (pctx_xset K y ob) ζm q Xh =
          uf_vexcl os i K x.2 y ζm q Xh.
      { destruct ob; simpl; [rewrite Hy /=; apply uf_vexcl_bset|done]. }
      rewrite Euf.
      have Hpy : pm = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpx.
      iIntros "(%Hp & %Hap & %γ & %fbs & %tπs & %Hpure & %Hγ & Sto & Sl & Sibs & Kf)".
      destruct Hpure as (Hlen & Hal & Htp & Hfr & [Hcp Hnm] & Htd & Hms & Hmp & Hxn).
      have Hp' : upat_p (pctx_xset (PUnionF UL tyl os i w K) x ob).2 = uf_pat os i.
      { rewrite -Hp. apply upat_p_ext=> j. destruct (decide (j = i)) as [->|Hj].
        - rewrite (Ex y eq_refl) Hy. split; by eexists.
        - by rewrite (Ex2 y eq_refl j Hj). }
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπi') "(Kf & %Hk & %Hkm)"; [done..|].
      set vm := uf_pat os i.
      have Hvi : vm !! fin_to_nat i = Some true := uf_pat_self os i.
      have Hb := union_offset_bound UL 𝔄l i.
      have Hfi := λ π, union_tpin_field _ _ _ _ _ _ π i Htp Hlen Hvi.
      have HlT : ∀ π, length (bt_bytes (tπ π)) = union_size UL 𝔄l by intros π; rewrite (proj1 (Htp π)).
      have Hlk : ∀ π, length (bt_bytes (tπi' π)) = syn_bsize (𝔄l !!ₗ i).
      { intros π. rewrite Hk -(proj1 (Hfi π)). destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      have Hagr : ∀ π (j: fin (length 𝔄l)), j ≠ i → vm !! fin_to_nat j = Some true → ∀ k,
          union_offset UL 𝔄l i ≤ k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i) →
          bt_bytes (tπi' π) !! (k - union_offset UL 𝔄l i) = bt_bytes (tπ π) !! k.
      { intros π j Hji Hj k Hk'. destruct (pctx_in_region K) eqn:Hreg.
        - exfalso. apply orb_True in Hux1 as [Hh|Hn].
          + rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K).
          + apply Hji. by apply (uf_pat_nosibs_only os i j).
        - rewrite (Hk π) ?Hreg. by apply (Hfi π). }
      set Tπ := λ π, list_inserts (union_offset UL 𝔄l i) (bt_bytes (tπi' π)) (bt_bytes (tπ π)).
      destruct (union_tpin_tbuild UL 𝔄l fbs vm (fin_upd tπs i tπi') Tπ) as [ET Htp'].
      { intros π. by rewrite /Tπ length_inserts (proj1 (Htp π)). }
      { done. }
      { intros π j Hj. destruct (decide (j = i)) as [->|Hji].
        - rewrite fin_upd_eq. split; [done|]. intros k Hk'. rewrite /Tπ lookup_inserts_gen Hlk.
          rewrite decide_True //. rewrite decide_True; [done|]. rewrite HlT. lia.
        - rewrite fin_upd_ne //. destruct (union_tpin_field _ _ _ _ _ _ π j Htp Hlen Hj) as (Hlj & _ & Hfj).
          split; [done|]. intros k Hk'. rewrite (Hfj k Hk') /Tπ lookup_inserts_gen Hlk.
          case_decide as Hin; [|done]. rewrite decide_True; [|rewrite HlT; lia]. by rewrite (Hagr π j). }
      { intros π k Hfr'. rewrite /Tπ lookup_inserts_gen decide_False; [by apply (proj2 (proj2 (Htp π)))|].
        rewrite Hlk. by apply Hfr'. }
      have HTπ : ∀ π, Tπ π = if pctx_in_region K then
          list_inserts (union_offset UL 𝔄l i + pctx_hole_offset K y) (bt_bytes (tπh' π)) (bt_bytes (tπ π))
        else bt_bytes (tπ π).
      { intros π. rewrite /Tπ (Hk π). destruct (Hfi π) as (Hli & Hins & _).
        destruct (pctx_in_region K) eqn:Hreg; [|done].
        have HlTπ := HlT π. destruct (Hself I π) as [Hs1 Hs2]. apply ins_change_step; [lia|done|rewrite Hl; lia]. }
      iExists (λ π, bt_leaf (union_tbuild UL 𝔄l fbs vm (λ j, bt_bytes (fin_upd tπs i tπi' j π)))).
      iSplitL; last first.
      { iSplit; iPureIntro; intros π; rewrite /bt_leaf /= ?ET; [done|].
        rewrite bt_marks_BT ?length_replicate // (Hnm π) /Tπ length_inserts HlT -Hlen.
        destruct (pctx_in_region K); [|done]. symmetry. apply list_inserts_none_nones. }
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbs, (fin_upd tπs i tπi'). iFrame "Sto Sl".
      iSplitR.
      { iPureIntro. refine (conj _ (conj _ (conj _ (conj _ (conj (conj _ _) (conj _ (conj _ _)))))));
          [done|done|done| | | |by apply union_tbuild_tdep| |].
        - (* the rest of the storage *)
          rewrite (Ex1 y eq_refl). destruct (pctx_in_region K) eqn:Hreg; [|done].
          destruct ob as [fb|]; [|done]. destruct Hfr as [Hpl (B & HlB & HB & HBf)].
          split; [done|]. exists (list_inserts (union_offset UL 𝔄l i + pctx_hole_offset K y) fb B).
          set π := @inhabitant _ proph_asn_inhabited.
          destruct (Hself I π) as [Hs1 _]. destruct (Hc π) as [_ Hlfb].
          destruct (Hfi π) as (Hli & _ & _).
          split_and!.
          + by rewrite length_inserts.
          + rewrite HB /union_fchunks union_merge_at_fchunks //. lia.
          + intros k Hk'. rewrite lookup_inserts_gen decide_False; [by apply HBf|].
            have := Hk' i Hvi. lia.
        - (* the pins of the chunks *)
          intros π. rewrite /union_fchunks /bt_leaf /= ET HTπ (Ex1 y eq_refl).
          destruct (pctx_in_region K) eqn:Hreg; last first.
          + rewrite -/(union_fchunks UL 𝔄l _) (Hcp π). apply prfn_uchunks_ext_i.
            rewrite xset_masks // (prfn_bmask_noreg K y ζm (fcode i ++ q) r r') //. by rewrite Hpr Hpr'.
          + have Hn : ∀ j, j ≠ i → uentries_rfn os ζm q x.2 -!! j = None.
            { intros j Hji. apply orb_True in Hux1 as [Hh|Hn].
              - rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K).
              - apply Is_true_true in Hn. rewrite uentries_rfn_lookup (proj1 (unosibs_spec os i) Hn j Hji) //. }
            have Hcpπ := Hcp π. rewrite /union_fchunks (prfn_uchunks_only _ _ _ _ _ Hn) in Hcpπ.
            rewrite (prfn_uchunks_only _ _ _ _ _ Hn) xset_masks //.
            have HM : ∀ r'', prfn_pmeta r'' = pm →
                prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r'') (syn_bsize (𝔄l !!ₗ i)) π =
                list_inserts (pctx_hole_offset K y) (prfn_bmask r'' (length (bt_bytes (tπh π))) π)
                  (prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π).
            { intros r'' Hr''. by apply (Hmp (Is_true_eq_left _ Hreg)). }
            destruct (Hself I π) as [Hs1 Hs2]. destruct (Hfi π) as (Hli & Hins & _). have HlTπ := HlT π.
            have HlMf : length (prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π) =
                syn_bsize (𝔄l !!ₗ i) by apply length_prfn_bmask.
            rewrite (HM r') //. destruct ob as [fb|].
            * destruct (Hc π) as [Hh Hlfb]. rewrite Hh /prfn_breg -Hlfb.
              apply union_fchunks_write; [done|by rewrite length_prfn_bmask|]. lia.
            * destruct (Hc π) as [Hh Hinc]. rewrite Hh.
              have Hsl : bt_bytes (tπh π) = list_slice (union_offset UL 𝔄l i + pctx_hole_offset K y)
                  (length (prfn_bmask r (length (bt_bytes (tπh π))) π)) (bt_bytes (tπ π)).
              { rewrite length_prfn_bmask. symmetry. apply list_slice_inserts_self.
                - lia.
                - rewrite -(ins_change_step _ _ (bt_bytes (tπs i π))); [|lia|done|lia]. by rewrite Hs2. }
              have Hk' := union_fchunks_keep (union_chs UL 𝔄l) x.1 (union_offset UL 𝔄l i) (pctx_hole_offset K y)
                (bt_bytes (tπ π)) (prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π)
                (prfn_bmask r (length (bt_bytes (tπh π))) π) (prfn_bmask r' (length (bt_bytes (tπh π))) π)
                Hcpπ ltac:(by rewrite -(HM r)) Hinc ltac:(by rewrite !length_prfn_bmask)
                ltac:(rewrite length_prfn_bmask HlMf; lia).
              rewrite -Hsl in Hk'. exact Hk'.
        - (* no marks *)
          intros π. rewrite /bt_leaf /= bt_marks_BT // length_replicate //.
        - (* the masks of the fields *)
          destruct (pctx_in_region K) eqn:Hreg; last first.
          { apply (union_msep_ext_i _ _ _ (pctx_rfn K y ζm (fcode i ++ q) r)); [|done].
            intros π. rewrite xset_masks // (prfn_bmask_noreg K y ζm (fcode i ++ q) r r') //. by rewrite Hpr Hpr'. }
          intros j1 j2 rj Hne Hs1 Hj2. exfalso. apply orb_True in Hux1 as [Hh|Hn].
          { rewrite pctx_in_region_hasptr in Hreg. by destruct (pctx_hasptr K). }
          apply Is_true_true in Hn. have Hn' := proj1 (unosibs_spec os i) Hn.
          destruct (decide (j2 = i)) as [->|Hj2i].
          + destruct Hs1 as [? Hs1]. rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // in Hs1.
            by rewrite uentries_rfn_lookup Hn' in Hs1.
          + rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) // uentries_rfn_lookup Hn' // in Hj2.
        - (* the mask plug law of the field *)
          split; [|done].
          eapply pctx_mplug_change; [done| |apply xset_hole_offset|done|done|done].
          intros. apply xset_masks; done. }
      iSplitR; [done|]. iSplitL "Sibs".
      { iApply (big_sepL_mono with "Sibs"). intros k j _. case_decide as Hji; [done|].
        rewrite fin_upd_ne // !uentries_rfn_lookup (Ex2 y eq_refl j Hji). done. }
      rewrite fin_upd_eq. iFrame "Kf".
    - (* an opened node *)
      iIntros "[Tok Kf]". iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Tok Kf". iSplit; iPureIntro; done.
    - (* a part seen as an array *)
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk].
      iIntros "([%Hlx %Hk0] & Kf)".
      have Ex : parray_set ka wa (pctx_xset (PAsArray ka tya wa K) x ob) = pctx_xset K (parray_set ka wa x) ob.
      { destruct ob; [|done]. by rewrite /= decide_True // parray_set_array_to_list. }
      have Exl : length (pctx_xset (PAsArray ka tya wa K) x ob) = ka.
      { destruct ob; [|done]. by rewrite /= decide_True // length_array_to_list. }
      rewrite Ex. iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Kf". iSplit; [done|]. iSplit; iPureIntro; done.
    - (* the focused element of a slice *)
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk].
      iIntros "([%Hok %Hk] & %tπs & %tπk & %Htk & %Htπ & %Hsl & Sibs & Kf)".
      have Ex : pctx_xset (PSliceAt lt0 px w K) x ob = <[px_len px 0 := pctx_xset K (nth (px_len px 0) x w) ob]> x.
      { destruct ob; [done|]. by rewrite /= list_insert_nth_id. }
      rewrite Ex length_insert nth_list_insert //.
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπk') "(Kf & %Hkb & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπk' π)) = length (bt_bytes (tπk π)).
      { intros π. rewrite Hkb. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      have Hlt : px_len px 0 < length tπs by eapply lookup_lt_Some.
      iExists (elems_tree (<[px_len px 0 := tπk']> tπs)). iSplitL.
      { iSplit; [done|]. iExists (<[px_len px 0 := tπk']> tπs), tπk'.
        rewrite big_sepL2_insert_triv_l; [|intros; by rewrite decide_True].
        rewrite big_sepL2_insert_triv_r; [|intros; by rewrite decide_True].
        iFrame "Sibs Kf". iPureIntro. split_and!; [by rewrite list_lookup_insert|done|].
        intros π j tπj Hj. rewrite list_lookup_insert_ne //. by apply Hsl. }
      iSplit; iPureIntro; intros π; cbv beta;
        destruct (elems_tree_replace tπs _ tπk tπk' (syn_bsize 𝔄s) π Htk (Hsl π) (Hlk π)) as [E1 E2];
        destruct (elems_tree_self tπs _ tπk (syn_bsize 𝔄s) π Htk (Hsl π)) as (Hs1 & Hs2 & Hs3);
        rewrite Htπ ?E1 ?E2 ?(Hkb π) ?(Hkm π); destruct (pctx_in_region K) eqn:Hreg; try done.
      + destruct (Hself I π) as [Hh1 _].
        apply ins_change_step; [done|done|rewrite Hl; lia].
      + destruct (Hself I π) as [Hh1 _].
        apply ins_change_step; [rewrite !length_bt_marks; lia|done|rewrite length_pctx_rmk !length_bt_marks Hl; lia].
  Qed.
  (** ** Changing the hole at the same bytes and masks *)

  (** A change of the hole with the same masks keeps the masks of the region. *)
  Lemma pctx_mplug_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) pm n tπh :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = pm → prfn_pmeta r' = pm →
    (∀ π, prfn_bmask r' (length (bt_bytes (tπh π))) π = prfn_bmask r (length (bt_bytes (tπh π))) π) →
    pctx_mplug K x ζm q r pm n tπh →
    ∀ π, prfn_bmask (pctx_rfn K x ζm q r') n π = prfn_bmask (pctx_rfn K x ζm q r) n π.
  Proof.
    intros Hsw Htm Hpr Hpr' Hm Hmp π. destruct (pctx_in_region K) eqn:Hreg.
    - rewrite (Hmp (Is_true_eq_left _ Hreg) π r') // Hm -(Hmp (Is_true_eq_left _ Hreg) π r) //.
    - apply prfn_bmask_noreg; [done|done|done|by rewrite Hpr Hpr'].
  Qed.

  Lemma pctx_mplug_same' {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) pm n tπh tπh' :
    pctx_swf K → pctx_tpmok K → prfn_pmeta r = pm → prfn_pmeta r' = pm →
    (∀ π, bt_bytes (tπh' π) = bt_bytes (tπh π)) →
    (∀ π, prfn_bmask r' (length (bt_bytes (tπh π))) π = prfn_bmask r (length (bt_bytes (tπh π))) π) →
    pctx_mplug K x ζm q r pm n tπh → pctx_mplug K x ζm q r' pm n tπh'.
  Proof.
    intros Hsw Htm Hpr Hpr' Hb Hm Hmp Hreg π r'' Hr''.
    rewrite (pctx_mplug_same K x ζm q r r' pm n tπh) // Hb. by apply Hmp.
  Qed.

  (** The change of the hole to a hole at the same bytes and with the same masks. *)
  Lemma pctx_obgown_change_same {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxSwf K} bk n pm m x ζm q
      (r r': prfn 𝔅) tπh tπh' Xh bkh tπ d g tid l :
    prfn_pmeta r = pm → prfn_pmeta r' = pm → pm = syn_pmeta (pctx_get K x) →
    (∀ π, bt_bytes (tπh' π) = bt_bytes (tπh π)) →
    (∀ π, prfn_bmask r' (length (bt_bytes (tπh π))) π = prfn_bmask r (length (bt_bytes (tπh π))) π) →
    hole_rpin None r tπh tπh' →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ∃ tπ', pctx_obgownb bk o v iv K n pm m x ζm q r' tπh' Xh bkh tπ' d g tid l ∗
      ⌜∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)⌝ ∗ ⌜pctx_rmarks K x tπh' tπ tπ'⌝.
  Proof.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. rewrite /pctx_rmarks.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, Hsw, Htm, v, m, x, q, r, r', tπh, tπh', d, l, tπ |- *;
      intros Hpr Hpr' Hpx Hb Hm Hrp; simpl in Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end).
    - iIntros ([-> ->]). iExists tπh'. iSplit; [done|]. iSplit; iPureIntro; [done|]. intros π. simpl.
      rewrite list_inserts_full //. by rewrite !length_bt_marks Hb.
    - (* a field *)
      destruct Htm as [Htp Htm].
      cbn [pctx_obgownb]. rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hf & Fb & Kf & Fa & P)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (IH with "Kf") as (tπk') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs).
      have Ho : ∀ π, struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! length ((λ tπ, tπ π) <$> tπsb) =
          Some (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
      { intros π. rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      iSplitL.
      { iExists tπsb, tπk', tπsa, bs. iFrame. iPureIntro. split; [done|]. intros π.
        destruct (Hf π) as [Hf1 Hd]. rewrite Hk. split; [done|].
        intros j o' t Hj Hoj Ht. rewrite Hk. by apply (Hd j o' t). }
      iSplit; last first.
      { iPureIntro. intros π. destruct (Hf π) as [Hf1 Hd].
        set T := bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk :: tπsa) bs π).
        have Hrep : bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) =
            list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_marks (tπk' π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. apply bt_fill_mreplace; [done|by rewrite Hk|done]. }
        have Hid : T = list_inserts (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) (bt_marks (tπk π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_mreplace. }
        have HT : bt_marks (tπ π) = T by rewrite Htπ.
        have HlT : length T = length bs by rewrite /T length_bt_marks /struct_tree bt_bytes_fill length_fmap.
        match goal with |- _ = ?R =>
          change (bt_marks (struct_tree (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) (tπsb ++ tπk' :: tπsa) bs π) = R) end.
        rewrite HT Hrep (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2].
          apply ins_change_step; [rewrite length_bt_marks HlT; lia|by rewrite -Hid|rewrite length_pctx_rmk !length_bt_marks Hb; lia].
        + by rewrite -Hid. }
      iPureIntro. intros π. rewrite Htπ /struct_tree /bt_fill /= !fmap_app !fmap_cons /= Hk. done.
    - (* an owned pointer *)
      iIntros "(%tπ' & Pt & %Hok & #Vp & Fr & %Hd & %Hpin & %Hpin2 & %Hmp & Kf)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (pctx_obgown_mself K with "[//] Kf") as %Hmself.
      iDestruct (IH with "Kf") as (tπ'') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ. iSplitL; [|iSplit; iPureIntro; intros π; done].
      iExists tπ''. iFrame "Pt Fr Kf Vp".
      iPureIntro. split; [done|]. split; [done|].
      have Hlt0 : ∀ π, length (bt_bytes (tπ' π)) = length x.1.2 by intros π; rewrite Hpin prfn_breg_length.
      split; last split.
      2: { intros π. rewrite (Hkm π). destruct (pctx_in_region K) eqn:Hreg; [|apply Hpin2].
        destruct (Hself I π) as [Hs1 Hs2].
        apply (bmark_change (pctx_hole_offset K x.2) None x.1.2 (bt_bytes (tπ' π))
          (prfn_bmask (pctx_rfn K x.2 ζm (false :: q) r) (length x.1.2) π) (bt_marks (tπ' π))
          (bt_bytes (tπh π)) (prfn_bmask r (length (bt_bytes (tπh π))) π) (pctx_rmk K (bt_marks (tπh π)))
          (pctx_rmk K (bt_marks (tπh' π)))).
        - by rewrite (Hpin π).
        - apply Hpin2.
        - by rewrite length_prfn_bmask.
        - by rewrite length_bt_marks Hlt0.
        - rewrite -(Hlt0 π). lia.
        - done.
        - by rewrite -(Hmp (Is_true_eq_left _ Hreg) π r).
        - by apply Hmself.
        - by rewrite length_prfn_bmask.
        - by rewrite length_pctx_rmk length_bt_marks.
        - by rewrite length_pctx_rmk length_bt_marks Hb.
        - done.
        - apply pctx_rmk_rpin, Hrp. }
      2: { eapply pctx_mplug_same'; [exact Hsw|exact Htm|exact Hpr|exact Hpr'|exact Hb|exact Hm|exact Hmp]. }
      intros π. rewrite /prfn_breg (pctx_mplug_same K _ _ _ r r' pm _ tπh) // (Hk π). apply Hpin.
    - (* a sum *)
      cbn [pctx_obgownb]. destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpy : pm = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpx.
      iIntros "(%b1 & %b2 & %tπ' & %Htπ & Rest & Kf)".
      iDestruct (enum_rest_atb_ok with "Rest") as %[Hb1 _].
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ'') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (λ π, bt_mid (inr <$> b1) (tπ'' π) (inr <$> b2)). iSplitL.
      { iExists b1, b2, tπ''. iFrame. iPureIntro. done. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_mid_mreplace _ _ _ _ (f_equal length (Hk π))) (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. rewrite /psum_proj_or Hy.
        have Eb : length (inr <$> b1 : list fbyte) = length b1 by apply length_fmap.
        destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2]. rewrite -Hb1 -Eb.
          apply ins_change_step; [rewrite !length_bt_marks /= !length_app; lia
            |by rewrite -bt_mid_mreplace|rewrite length_pctx_rmk !length_bt_marks Hb; exact Hs1].
        + by rewrite -bt_mid_mreplace. }
      iPureIntro. intros π. by rewrite Htπ /bt_mid /= (Hk π).
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
    - (* the left part of a slice *)
      destruct Hsw as (Hs & Hsh & Hsw'). cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk].
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & Kf & R)]".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ1') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (λ π, bt_app (tπ1' π) (tπ2 π)). iSplitL.
      { iSplit; [done|]. iExists tπ1', tπ2. by iFrame. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_mreplace_l _ _ _ (f_equal length (Hk π))) (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2].
          rewrite (ins_change_step 0 _ (bt_marks (tπ1 π))); [done|rewrite !length_bt_marks /= ?length_app; lia
            |by rewrite -bt_app_mreplace_l|rewrite length_pctx_rmk !length_bt_marks Hb; lia].
        + by rewrite -bt_app_mreplace_l. }
      iPureIntro. intros π. by rewrite Htπ /bt_app /= (Hk π).
    - (* the right part of a slice *)
      destruct Hsw as (Hsh & Hs & Hsw'). cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk].
      iIntros "[%Hp (%tπ1 & %tπ2 & %Htπ & %Hl1 & L & Kf)]".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπ2') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (λ π, bt_app (tπ1 π) (tπ2' π)). iSplitL.
      { iSplit; [done|]. iExists tπ1, tπ2'. by iFrame. }
      iSplit; last first.
      { iPureIntro. intros π. cbv beta. rewrite Htπ (bt_app_mreplace_r _ _ _ (f_equal length (Hk π))) (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2]. rewrite -(Hl1 π).
          apply ins_change_step; [rewrite !length_bt_marks /= ?length_app; lia
            |by rewrite -bt_app_mreplace_r|rewrite length_pctx_rmk !length_bt_marks Hb; lia].
        + by rewrite -bt_app_mreplace_r. }
      iPureIntro. intros π. by rewrite Htπ /bt_app /= (Hk π).
    - (* the element of a slice of one element *)
      iIntros "[%Hl (%tπ1 & %Htπ & Kf)]".
      iDestruct (IH with "Kf") as (tπ1') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists (λ π, elems_tree [tπ1'] π). iSplitL.
      { iSplit; [done|]. iExists tπ1'. by iFrame. }
      iSplit; iPureIntro; intros π; [by rewrite Htπ /elems_tree /= (Hk π)|].
      cbn [pctx_in_region pctx_hole_offset]. rewrite Htπ /elems_tree !bt_marks_concat /= !app_nil_r (Hkm π). done.
    - (* the slice place of an array *)
      iIntros "(%Hs' & Kf & P)". destruct Hsw as [_ Hsw'].
      iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Kf P". iSplit; [done|]. iSplit; iPureIntro; done.
    - (* a union *)
      cbn [pctx_obgownb pctx_rmk pctx_in_region pctx_hole_offset].
      destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "[]"].
      have Hpy : pm = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpx.
      iIntros "(%Hp & %Hap & %γ & %fbs & %tπs & %Hpure & %Hγ & Sto & Sl & Sibs & Kf)".
      destruct Hpure as (Hlen & Hal & Htp & Hfr & [Hcp Hnm] & Htd & Hms & Hmp & Hxn).
      iDestruct (IH with "Kf") as (tπi') "(Kf & %Hk & %Hkm)"; [done..|].
      set vm := uf_pat os i.
      have Hvi : vm !! fin_to_nat i = Some true := uf_pat_self os i.
      have Hfi := λ π, union_tpin_field _ _ _ _ _ _ π i Htp Hlen Hvi.
      have Hmi : ∀ π, prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r') (syn_bsize (𝔄l !!ₗ i)) π =
          prfn_bmask (pctx_rfn K y ζm (fcode i ++ q) r) (syn_bsize (𝔄l !!ₗ i)) π.
      { intros π. by apply (pctx_mplug_same K _ _ _ r r' pm _ tπh). }
      destruct (union_tpin_tbuild UL 𝔄l fbs vm (fin_upd tπs i tπi') (λ π, bt_bytes (tπ π))) as [ET Htp'].
      { intros π. apply (proj1 (Htp π)). }
      { done. }
      { intros π j Hj. destruct (decide (j = i)) as [->|Hji].
        - rewrite fin_upd_eq (Hk π). destruct (Hfi π) as (Hli & _ & Hf'). by split.
        - rewrite fin_upd_ne //. destruct (union_tpin_field _ _ _ _ _ _ π j Htp Hlen Hj) as (Hlj & _ & Hfj).
          by split. }
      { intros π k Hf'. by apply (proj2 (proj2 (Htp π))). }
      iExists (λ π, bt_leaf (union_tbuild UL 𝔄l fbs vm (λ j, bt_bytes (fin_upd tπs i tπi' j π)))).
      iSplitL; last first.
      { iSplit; iPureIntro; intros π; rewrite /bt_leaf /= ?ET; [done|].
        rewrite bt_marks_BT ?length_replicate // (Hnm π).
        destruct (pctx_in_region K); [|done]. symmetry. apply list_inserts_none_nones. }
      iSplit; [done|]. iSplit; [done|]. iExists γ, fbs, (fin_upd tπs i tπi'). iFrame "Sto Sl".
      iSplitR.
      { iPureIntro. refine (conj _ (conj _ (conj _ (conj _ (conj (conj _ _) (conj _ (conj _ _)))))));
          [done|done|done|done| | |by apply union_tbuild_tdep| |].
        - intros π. rewrite /union_fchunks /bt_leaf /= ET -/(union_fchunks UL 𝔄l _) (Hcp π).
          by apply prfn_uchunks_ext_i.
        - intros π. rewrite /bt_leaf /= bt_marks_BT // length_replicate //.
        - by apply (union_msep_ext_i _ _ _ (pctx_rfn K y ζm (fcode i ++ q) r)).
        - split; [|done].
          eapply pctx_mplug_same'; [exact Hsw|exact Htm|exact Hpr|exact Hpr'|exact Hb|exact Hm|exact Hmp]. }
      iSplitR; [done|]. iSplitL "Sibs".
      { iApply (big_sepL_mono with "Sibs"). intros k j _. case_decide as Hji; [done|]. by rewrite fin_upd_ne. }
      rewrite fin_upd_eq. iFrame "Kf".
    - (* an opened node *)
      iIntros "[Tok Kf]". iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Tok Kf". iSplit; iPureIntro; done.
    - (* a part seen as an array *)
      cbn [pctx_obgownb pctx_in_region pctx_hole_offset pctx_rmk].
      iIntros "(%Hlx & Kf)". iDestruct (IH with "Kf") as (tπ') "(Kf & %Hk & %Hkm)"; [done..|].
      iExists tπ'. iFrame "Kf". iSplit; [done|]. iSplit; iPureIntro; done.
    - (* the focused element of a slice *)
      cbn [pctx_obgownb].
      iIntros "(%Hp & %tπs & %tπk & %Htk & %Htπ & %Hsl & Sibs & Kf)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (IH with "Kf") as (tπk') "(Kf & %Hk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπk' π)) = length (bt_bytes (tπk π)) by intros π; rewrite (Hk π).
      have Hlt : px_len px 0 < length tπs by eapply lookup_lt_Some.
      iExists (elems_tree (<[px_len px 0 := tπk']> tπs)). iSplitL.
      { iSplit; [done|]. iExists (<[px_len px 0 := tπk']> tπs), tπk'.
        rewrite big_sepL2_insert_triv_r; [|intros; by rewrite decide_True].
        iFrame "Sibs Kf". iPureIntro. split_and!; [by rewrite list_lookup_insert|done|].
        intros π j tπj Hj. rewrite list_lookup_insert_ne //. by apply Hsl. }
      iSplit; iPureIntro; intros π; cbv beta;
        destruct (elems_tree_replace tπs _ tπk tπk' (syn_bsize 𝔄s) π Htk (Hsl π) (Hlk π)) as [E1 E2];
        destruct (elems_tree_self tπs _ tπk (syn_bsize 𝔄s) π Htk (Hsl π)) as (Hs1 & Hs2 & Hs3).
      + by rewrite Htπ E1 (Hk π).
      + cbn [pctx_in_region pctx_hole_offset pctx_rmk]. rewrite Htπ E2 (Hkm π).
        destruct (pctx_in_region K) eqn:Hreg; [|done].
        destruct (Hself I π) as [Hh1 _].
        apply ins_change_step; [rewrite !length_bt_marks; lia|done|rewrite length_pctx_rmk !length_bt_marks Hb; lia].
  Qed.

  (** The condition on the new hole: [hole_ocond], or (keeping the recorded bytes) the same
      tree bytes with the same masks. *)
  Definition hole_same {𝔅} (r r': prfn 𝔅) (tπh tπh': proph btree) : Prop :=
    (∀ π, bt_bytes (tπh' π) = bt_bytes (tπh π)) ∧
    (∀ π, prfn_bmask r' (length (bt_bytes (tπh π))) π = prfn_bmask r (length (bt_bytes (tπh π))) π).

  Definition hole_cond {𝔅} (ob: option (list fbyte)) (r r': prfn 𝔅) (tπh tπh': proph btree)
      : Prop :=
    (hole_ocond ob r r' tπh tπh' ∨ ob = None ∧ hole_same r r' tπh tπh') ∧ hole_rpin ob r tπh tπh'.

  Lemma hole_rpin_same {𝔅} (r: prfn 𝔅) tπh : hole_rpin None r tπh tπh.
  Proof. intros π. apply rmarks_keep_refl. Qed.

  (** A new hole whose tree has no marks keeps them. *)
  Lemma hole_rpin_nomarks {𝔅} ob (r: prfn 𝔅) tπh tπh' :
    (∀ π, bt_marks (tπh' π) = replicate (length (bt_bytes (tπh' π))) None) → hole_rpin ob r tπh tπh'.
  Proof.
    intros H π. rewrite /hole_rpin_at H. destruct ob; [apply bmark_ok_none|apply rmarks_keep_none].
  Qed.

  Lemma hole_cond_same {𝔅} (r: prfn 𝔅) tπh : hole_cond None r r tπh tπh.
  Proof. split; [right; by split|apply hole_rpin_same]. Qed.

  (** The condition on the change of the hole at the field steps of unfolded unions: the steps
      are exclusive ([PctxUExcl]: no valid sibling, or below a pointer), or the change keeps the
      bytes and the masks of the hole (so those of the field, which the valid siblings
      overlap). *)
  Definition hole_ucond {𝔅 𝔄} (K: pctx 𝔅 𝔄) (ob: option (list fbyte)) (r r': prfn 𝔅)
      (tπh tπh': proph btree) : Prop :=
    PctxUExcl K ∨ ob = None ∧ hole_same r r' tπh tπh'.

  Lemma hole_ucond_same {𝔅 𝔄} (K: pctx 𝔅 𝔄) (r: prfn 𝔅) tπh : hole_ucond K None r r tπh tπh.
  Proof. right. by split. Qed.

  Lemma pctx_obgown_change {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxSwf K} bk n pm m x ζm q
      (r r': prfn 𝔅) tπh tπh' Xh bkh tπ d g tid l ob :
    prfn_pmeta r = pm → prfn_pmeta r' = pm → pm = syn_pmeta (pctx_get K x) →
    hole_cond ob r r' tπh tπh' → hole_ucond K ob r r' tπh tπh' →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ∃ tπ', pctx_obgownb bk o v iv K n pm m (pctx_xset K x ob) ζm q r' tπh' Xh bkh tπ' d g tid l ∗
      ⌜∀ π, bt_bytes (tπ' π) = if pctx_in_region K then
          list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π))
        else bt_bytes (tπ π)⌝ ∗ ⌜pctx_rmarks K x tπh' tπ tπ'⌝.
  Proof.
    intros Hpr Hpr' Hpx [Hc Hrp] Hux.
    cut (ob = None → hole_same r r' tπh tπh' →
      pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
      ∃ tπ', pctx_obgownb bk o v iv K n pm m (pctx_xset K x ob) ζm q r' tπh' Xh bkh tπ' d g tid l ∗
        ⌜∀ π, bt_bytes (tπ' π) = if pctx_in_region K then
            list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π))
          else bt_bytes (tπ π)⌝ ∗ ⌜pctx_rmarks K x tπh' tπ tπ'⌝).
    { intros Hsame. destruct Hux as [Hux|[Hob Hs]]; [|by apply Hsame].
      destruct Hc as [Hc|[Hob Hs]]; [by apply pctx_obgown_ochange|by apply Hsame]. }
    intros -> [Hb Hm]. iIntros "Fr". iDestruct (pctx_obgown_self K with "[//] Fr") as %Hself.
    iDestruct (pctx_obgown_change_same with "Fr") as (tπ') "(Fr & %Hb' & %Hm')"; [done..|].
    iExists tπ'. iFrame "Fr". iSplit; [|done]. iPureIntro. intros π. rewrite Hb'.
    destruct (pctx_in_region K) eqn:Hreg; [|done].
    rewrite Hb. symmetry. by apply Hself.
  Qed.


  (** A part of a split slice at a backend, at the refinement of its shape, is a slice place type
      or a leaf of current values (as [ltype_own_part_gen], [typing/lpath.v]). *)
  Local Lemma ltype_obownb_part_gen {iv: bool} {𝔄} (lt: lty 𝔄) :
    match 𝔄 return lty 𝔄 → Prop with
    | sliceₛ _ => λ lt, ∀ bk o v m p es tπ d g tid l,
        ltype_obownb bk o false v iv lt m p (slice_join (lty_rshape lt) es) tπ d g tid l -∗ ⌜lty_rpshape lt⌝
    | _ => λ _, True
    end lt.
  Proof.
    induction 𝔄, lt as [| | | | |𝔄 lt' α IH| | | | | |𝔄 ty|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; try done; try (destruct 𝔄; done);
      try (destruct 𝔄; try done; iIntros (???????????) "_"; iPureIntro; done).
    all: try (destruct 𝔄; try done; iIntros (bk o v m p es tπ d g tid l) "H";
      cbn [lty_rshape slice_join ltype_obownb]; try destruct v;
      try unfold bleaf; try unfold rleaf_bown; try unfold leaf_bownb;
      first [by iDestruct "H" as (?) "[_ []]" | by iDestruct "H" as (??) "[_ []]" | by iDestruct "H" as "[]"]).
    - destruct 𝔄; try done. iIntros (bk o v m p es tπ d g tid l) "H".
      destruct (lty_ofty_case lt') as [[ty ->]|Ho]; [iPureIntro; done|].
      iDestruct (ltype_bown_shrblk_sized with "H") as %Hs; [done|].
      destruct Hs as [Hs|Hs]; [by apply syn_sized_slice in Hs|].
      apply andb_prop in Hs as [_ Hs]. iPureIntro. simpl.
      apply lty_sshape_rpshape, lty_sshapeb_sshape. by rewrite -lty_ushapeb_slice.
    - simpl in IH1, IH2 |- *. iIntros (bk o v m p es tπ d g tid l) "(_ & %tπ1 & %tπ2 & _ & H1 & H2)".
      iDestruct (IH1 with "H1") as %?. iDestruct (IH2 with "H2") as %?. iPureIntro. done.
    - destruct 𝔄; try done. simpl in IHo |- *. iIntros (bk o v m p es tπ d g tid l) "H".
      rewrite /opened_bnode; destruct p; try done. iDestruct "H" as "[_ H]". by iApply IHo.
    - iIntros (???????????) "_". iPureIntro. done.
  Qed.

  (** The refinement of a place at a backend has the metadata of its value. *)
  Lemma ltype_obownb_rfn_pmeta {iv: bool} {o 𝔄} bk (lt: lty 𝔄) v m p x ζm q tπ d g tid l :
    ltype_obownb bk o false v iv lt m p (lty_rfn lt x ζm q) tπ d g tid l -∗
    ⌜prfn_pmeta (lty_rfn lt x ζm q) = syn_pmeta x⌝.
  Proof.
    revert bk iv v m p x ζm q tπ d g tid l.
    induction 𝔄, lt as [| | | |𝔄l L u lts IH| | | | | | | | |𝔄 lt1 lt2 px _ _| |𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros bk iv v m p x ζm q tπ d g tid l; iIntros "H";
      try (lazymatch goal with |- context [ShrBlocked ?lt _] =>
        let Ho := fresh "Ho" in let ty := fresh "ty" in destruct (lty_ofty_case lt) as [[ty ->]|Ho]; [iPureIntro; by rewrite /= prfn_pmeta_inl|];
        iDestruct (ltype_bown_shrblk_sized with "H") as %Hs; [done|];
        iPureIntro; destruct Hs as [Hs|Hs]; [by rewrite prfn_pmeta_sized // syn_pmeta_sized|];
        apply andb_prop in Hs as [_ Hs]; cbn [lty_rfn]; by apply lty_rfn_pmeta, lty_ushapeb_pmok end);
      try (iPureIntro; by rewrite /= prfn_pmeta_inl);
      try (iPureIntro; apply lty_rfn_pmeta; done).
    - destruct u; [|iPureIntro; by rewrite lty_rfn_struct prfn_pmeta_gstruct].
      rewrite lty_rfn_struct prfn_pmeta_gstruct /=. iDestruct "H" as (tπs bs) "(_ & H & _)".
      change (syn_pmeta x) with (default PMThin (last (fields_pmeta x))).
      iStopProof. match goal with |- context [tstruct_goffsets L 𝔄l ?pm] =>
        generalize (tstruct_goffsets L 𝔄l pm) end. generalize (pat_struct p) 0%nat tπs.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros ps j tπs' offsets; [by destruct v; iIntros|].
      destruct x as [y x]. destruct offsets as [|o' offsets]; [by destruct v; iIntros "[]"|].
      destruct tπs' as [|tπ1 tπs']; [by destruct v; iIntros "[]"|].
      destruct lts as [|lt' lts'].
      + destruct x. destruct v; iIntros "[H1 H2]";
          iDestruct (Hlt with "H1") as %Hp; iPureIntro; simpl; by rewrite Hp.
      + destruct v; iIntros "[H1 H2]"; iDestruct (IH' with "H2") as %Hp; iPureIntro; move: Hp;
          destruct x as [y1 x1]; simpl; done.
    - iAssert ⌜lty_rpshape lt1 ∧ lty_rpshape lt2⌝%I as %Hs.
      { iDestruct "H" as "(_ & %tπ1 & %tπ2 & _ & H1 & H2)".
        have G1 := ltype_obownb_part_gen (iv:=iv) lt1; have G2 := ltype_obownb_part_gen (iv:=iv) lt2;
        simpl in G1, G2; iDestruct (G1 with "H1") as %?; iDestruct (G2 with "H2") as %?; done. }
      destruct Hs as [Hs1 Hs2]. iPureIntro. cbn [lty_rfn].
      rewrite prfn_pmeta_slice length_app !length_lty_rfn_rpshape // -length_app take_drop //.
    - simpl. rewrite /opened_bnode. destruct p; try done. iDestruct "H" as "[_ H]". by iApply IHo.
  Qed.

  (** The hole of a plugged place at byte trees (at some location). *)
  Lemma ltype_obown_plug_hole {iv: bool} {o 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoRef K} `{!PctxSwf K} bk v
      (lt: lty 𝔅) m p r x ζm q tπ d g tid l :
    prfn_lshape lt r →
    ltype_obownb bk o false v iv (pctx_plug K lt) m (pctx_pat K p) (pctx_rfn K x ζm q r) tπ d g tid l ⊢
    ∃ tπh bkh lh, ltype_obownb bkh o false (pctx_hfat K v) (pctx_hinv K iv) lt (pctx_mode K m) p r tπh
      (pctx_depth K d) g tid lh.
  Proof.
    rename select (PctxNoRef K) into HK. rewrite /PctxNoRef in HK.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm].
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in bk, iv, HK, Hsw, Htm, v, lt, p, r, m, x, q, d, l, tπ |- *;
      intros Hlsh; simpl in HK, Hsw, Htm; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end).
    - iIntros "H". iExists tπ, bk, l. by iFrame.
    - destruct Htm as [Htp Htm]. cbn [pctx_plug pctx_pat pctx_rfn].
      rewrite (ltype_obown_gstruct_field bk).
      iIntros "(%tπsb & %tπk & %tπsa & %bs & _ & _ & Kid & _)".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|].
      iExists tπh, bkh, lh. cbn [pctx_hfat pctx_mode pctx_depth].
      rewrite (andb_fat_comm u (hnilb la) v). by iFrame.
    - destruct x as [[l' bs] y]. cbn [pctx_plug pctx_pat pctx_rfn ltype_obownb]. rewrite /own_bnodeb.
      iIntros "(%tπ' & _ & _ & _ & _ & _ & _ & _ & Kid)".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; last first.
      { iIntros "H". cbn [ltype_obownb]. rewrite /sum_bnodeb /prfn_dummy. by iDestruct "H" as "[]". }
      cbn [ltype_obownb]. rewrite sum_bnodeb_sum.
      iIntros "(%b1 & %b2 & %tπ' & _ & _ & Kid)".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - done.
    - done.
    - done.
    - destruct Hsw as (Hs & Hsh & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      cbn [ltype_obownb]. rewrite /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
      { iIntros "[% _]". naive_solver. }
      rewrite take_app_length' ?drop_app_length'; [|by rewrite (length_pctx_rfn K) // length_take_le..].
      rewrite slice_join_pctx_rfn //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iIntros "[_ (%tπ1 & %tπ2 & _ & Kid & _)]".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - destruct Hsw as (Hsh & Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      cbn [ltype_obownb]. rewrite /concat_bnode length_app (length_pctx_rfn K) // length_lty_rfn_pshape //
        -length_app take_drop.
      destruct (decide (px_len px (length x) ≤ length x)) as [Hk|Hk]; last first.
      { iIntros "[% _]". naive_solver. }
      rewrite take_app_length' ?drop_app_length'; [|by rewrite length_lty_rfn_pshape // length_take_le..].
      rewrite slice_join_pctx_rfn //.
      rewrite (ltype_bown_nonleaf false (pctx_plug K lt)); [|by apply pctx_sstep_fatb].
      iIntros "[_ (%tπ1 & %tπ2 & _ & _ & Kid)]".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      destruct x as [|x0 [|x1 xs]]; cbn [ltype_obownb]; rewrite /array_bnode /=;
        [by iIntros "[% _]"| |by iIntros "[% _]"].
      iIntros "[_ (%tπs & _ & Els)]". rewrite /elems_bnode.
      iDestruct (big_sepL2_length with "Els") as %Hn.
      destruct tπs as [|tπ1 [|]]; [done| |done].
      rewrite big_sepL2_singleton /pat_nth /= ?Nat.mul_0_l shift_thin_ptr_0_nat.
      iDestruct (IH with "Els") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - destruct Hsw as (Hs & Hsw').
      cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      cbn [ltype_obownb]. rewrite /asslice_bnode parray_to_list_set; [|by rewrite (length_pctx_rfn K) // length_array_to_list].
      rewrite -(pctx_rfn_sstep K) //.
      iIntros "[Kid _]". iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr pctx_hinv].
      case_decide as Hp; last first.
      { iIntros "H". cbn [ltype_obownb]. rewrite /union_cnode /prfn_dummy. by iDestruct "H" as "[]". }
      have [y Hy] := uf_pat_lookup _ _ _ Hp.
      rewrite /union_get Hy. cbn [default]. rewrite ltype_obown_union_field //.
      iIntros "(_ & %γ & %fbs & %tπs & _ & _ & _ & _ & _ & Kid)".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      rewrite /= /opened_bnode. iIntros "[_ H]".
      iDestruct (IH with "H") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      cbn [ltype_obownb]. rewrite /asarray_bnode. iIntros "[[%Hk0 %Hes] Kid]".
      have Hlen : length x = ka.
      { rewrite -(length_arr_rfn ka x (pctx_rfn K (parray_set ka wa x) ζm (fcode 0 ++ q) r)) -Hes.
        apply length_arr_split. }
      iRevert "Kid". rewrite arr_rfn_len // arr_join_split;
        [|apply lty_rshape_array|by intros|by apply pctx_rfn_lshape]. iIntros "Kid".
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
    - cbn [pctx_plug pctx_pat pctx_rfn pctx_hfat pctx_mode pctx_depth pctx_thin_ptr].
      cbn [ltype_obownb]. rewrite /sliceat_bnode /pat_nth /=.
      iIntros "([_ %Hk] & %tπs & _ & E)". rewrite length_imap in Hk.
      iDestruct (elems_bnode_focus (px_len px 0) _ _ _ _ x w with "E") as (tπk _) "[_ Kid]"; [done|].
      iDestruct (IH with "Kid") as (tπh bkh lh) "H"; [done..|]. iExists tπh, bkh, lh. by iFrame.
  Qed.

  (** ** Opening and closing at the root of a place, in [Owned] mode *)

  (** The rest of a place at any tree of the root. *)
  Definition pctx_obgownx (o v iv: bool) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n: nat) (pm: ptr_meta) (m: nat)
      (x: ~~𝔄) (ζm: blk_map) (q: lpath) (r: prfn 𝔅) (tπh: proph btree) (Xh: option nat → list nat) (bkh: bkend)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ tπ, pctx_obgown o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l.

  (** The value of the hole of a place has the metadata of its refinement. *)
  Lemma ltype_own_gplug_pmeta {iv: bool} {o 𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxSwf K} v (lt: lty 𝔅)
      m p x ζm q q' d g tid l :
    ltype_own_ogcp o false v iv (pctx_plug K lt) (Owned m) (pctx_pat K p)
      (pctx_rfn K x ζm q (lty_rfn lt (pctx_get K x) ζm q')) d g tid l ⊢
    ⌜prfn_pmeta (lty_rfn lt (pctx_get K x) ζm q') = syn_pmeta (pctx_get K x)⌝.
  Proof.
    rewrite ltype_own_bown. iIntros "[%tπ H]".
    iDestruct (ltype_obown_plug_hole with "H") as (tπh bkh lh) "H"; [apply lty_rfn_lshape|].
    by iApply (ltype_obownb_rfn_pmeta with "H").
  Qed.

  (** ** The rest of a place without its trees *)

  Lemma pctx_obgown_ogown {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh tπ
      d g tid l :
    pctx_obgown o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ pctx_ogown o v iv K n pm m x ζm q d g tid l.
  Proof. iIntros "H". iExists r, tπh, Xh, bkh, tπ. iFrame. Qed.

  Lemma pctx_obgownx_ogown {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh d g tid l :
    pctx_obgownx o v iv K n pm m x ζm q r tπh Xh bkh d g tid l ⊢ pctx_ogown o v iv K n pm m x ζm q d g tid l.
  Proof. iIntros "[%tπ Fr]". by iApply pctx_obgown_ogown. Qed.

  (** The pure facts of the rest. *)
  Lemma pctx_obgownx_in {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh d g tid l :
    pctx_obgownx o v iv K n pm m x ζm q r tπh Xh bkh d g tid l -∗ ⌜pctx_in K x⌝.
  Proof. rewrite pctx_obgownx_ogown. apply pctx_own_in. Qed.
  Lemma pctx_obgownx_mode_le {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh d g tid l :
    pctx_obgownx o v iv K n pm m x ζm q r tπh Xh bkh d g tid l -∗ ⌜pctx_mode K 0 ≤ d⌝.
  Proof. rewrite pctx_obgownx_ogown. apply pctx_own_mode_le. Qed.
  Lemma pctx_obgownx_hfat_kind {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh d g tid l :
    pctx_obgownx o v iv K n pm m x ζm q r tπh Xh bkh d g tid l -∗
    ⌜pctx_fat K v = false → pctx_hfat K v = true → syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin⌝.
  Proof. rewrite pctx_obgownx_ogown. apply pctx_own_hfat_kind. Qed.

  Lemma fields_obown_depth_mono {iv: bool} {o} bk m {𝔄l} offsets (lts: hlist lty 𝔄l) rs tπs d g d' g' tid l :
    d ≤ d' → g ≤ g' → fields_obownb bk o iv m offsets lts rs tπs d g tid l ⊢ fields_obownb bk o iv m offsets lts rs tπs d' g' tid l.
  Proof.
    intros ??. rewrite /fields_obownb.
    rewrite -(hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m) true).
    apply fields_bnode_hmap_lastb_mono, HForall_forall=> ????????. by apply ltype_bown_owned_depth_mono.
  Qed.
  Lemma fields_ogbown_depth_mono {iv: bool} {o} bk b m {𝔄l} offsets (lts: hlist lty 𝔄l) rs tπs d g d' g' tid l :
    d ≤ d' → g ≤ g' → fields_ogbownb bk o b iv m offsets lts rs tπs d g tid l ⊢ fields_ogbownb bk o b iv m offsets lts rs tπs d' g' tid l.
  Proof.
    intros ??. rewrite /fields_ogbownb. destruct b; [|by apply fields_obown_depth_mono].
    apply fields_bnode_hmap_lastb_mono, HForall_forall=> ????????. by apply ltype_bown_owned_depth_mono.
  Qed.

  Lemma pctx_obgown_depth_mono {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk n pm m x ζm q r tπh Xh bkh tπ
      d g d' g' tid l :
    d ≤ d' → g ≤ g' →
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d' g' tid l.
  Proof.
    induction K in bk, iv, v, m, x, q, r, tπh, d, d', l, tπ |- *; intros ??; simpl.
    - done.
    - iIntros "(%a & %b & %c & %bs & $ & $ & Fb & Fr & Fa & $)".
      iSplitL "Fb"; [by iApply (fields_obown_depth_mono with "Fb")|].
      iSplitL "Fr"; [by iApply IHK|]. by iApply (fields_ogbown_depth_mono with "Fa").
    - iIntros "(%tπ' & $ & $ & $ & $ & %Hd & $ & $ & $ & Fr)". iSplit; [iPureIntro; lia|].
      iApply (IHK with "Fr"); lia.
    - destruct (psum_proj i x); [|by iIntros "[]"].
      iIntros "(%b1 & %b2 & %tπ' & $ & $ & Fr)". by iApply IHK.
    - done.
    - done.
    - done.
    - iIntros "($ & %a & %b & $ & Fr & R)". iSplitL "Fr"; [by iApply IHK|].
      by iApply (ltype_bown_owned_depth_mono with "R").
    - iIntros "($ & %a & %b & $ & $ & L & Fr)". iSplitL "L"; [by iApply (ltype_bown_owned_depth_mono with "L")|].
      by iApply IHK.
    - iIntros "($ & %a & $ & Fr)". by iApply IHK.
    - iIntros "($ & Fr & $)". by iApply IHK.
    - destruct (x.2 -!! i); [|done].
      iIntros "($ & $ & %γ & %fbs & %tπs & $ & $ & $ & $ & Sibs & Fr)". iSplitL "Sibs"; [|by iApply IHK].
      iApply (big_sepL_mono with "Sibs"). intros k j _. case_decide; [done|].
      apply uchild_mono; [done|]. intros c c' Hc Hc'. rewrite Hc in Hc'. injection Hc' as <-.
      rewrite /ults_bcs hmap_hlookup in Hc. destruct (os +!! j) as [lt|]; [|done]. injection Hc as <-.
      intros. by apply ltype_bown_owned_depth_mono.
    - iIntros "($ & Fr)". by iApply IHK.
    - iIntros "($ & Fr)". by iApply IHK.
    - iIntros "($ & %tπs & %tπk & $ & $ & $ & Sibs & Fr)". iSplitL "Sibs"; [|by iApply IHK].
      iApply (big_sepL2_mono with "Sibs"). intros j ?? _ _. case_decide; [done|].
      by apply ltype_bown_owned_depth_mono.
  Qed.

  (** ** The evaluation of the place of the hole *)

  (** The load of a pointer from its cell at a backend, through the guard of the storages
      ([bkfbytes_guard]; no later). *)
  Lemma wp_ptr_vcell_atb_load E bk k (l l': thin_ptr) pm bs :
    ↑naN ⊆ E → pm_kind pm = k →
    bk_wf bk -∗ ptr_vcell_atb bk l l' pm bs -∗
    WP Load Na1Ord (ptr_mty k) #l @ E {{ w, ⌜w = MLitV (ptr_value l' pm)⌝ ∗ ptr_vcell_atb bk l l' pm bs }}.
  Proof.
    iIntros (HE Hk) "#W C". iEval (rewrite ptr_vcell_atb_eq bkmt_b) in "C".
    iDestruct "C" as "(B & %Hpv & %Hal)". rewrite /ptr_vbytes Hk in Hpv.
    iAssert (bkbytes bk l bs &&{↑naN}&&> l ↦b bs)%I as "#Gd".
    { rewrite /bkbytes -gfbytes_bytes. iApply bkfbytes_guard; [|done].
      trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|done]. }
    iMod lc_zero as "Lc0".
    iApply (wp_load_na_guarded E l (ptr_mty k) bs _ (bkbytes bk l bs) 0 with "[$Gd $B $Lc0]");
      [done|by rewrite mty_align_ptr_mty|exact Hpv|solve_check_value_triv|].
    iIntros "!> B". iSplit; [done|]. rewrite ptr_vcell_atb_eq bkmt_b.
    iFrame. iPureIntro. split; [|done]. by rewrite /ptr_vbytes Hk.
  Qed.

  Lemma wp_ptr_bcellb_load E bk k (l l': thin_ptr) pm tπ :
    ↑naN ⊆ E → pm_kind pm = k →
    bk_wf bk -∗ ptr_bcellb bk l l' pm tπ -∗
    WP Load Na1Ord (ptr_mty k) #l @ E {{ w, ⌜w = MLitV (ptr_value l' pm)⌝ ∗ ptr_bcellb bk l l' pm tπ }}.
  Proof.
    iIntros (HE Hk) "#W (%bs & %Hbs & C)".
    iApply (wp_wand with "[C]"); [by iApply (wp_ptr_vcell_atb_load with "W C")|].
    iIntros (w) "[$ C]". iExists bs. by iFrame.
  Qed.

  (** The metadata of the pointee of a pointer step ([pctx_rpmeta]) is that of its value unless
      the hole is on a tail path below it. *)
  Lemma pctx_rpmeta_nfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) x pm :
    pctx_fat K true = false → pctx_rpmeta K x pm = syn_pmeta x.
  Proof.
    revert x. induction K; intros x Hf; try done.
    2: { simpl in *. by apply IHK. }
    simpl in Hf |- *. destruct u; [|done].
    change (default PMThin (last (fields_pmeta x))) with (syn_pmeta (𝔄:=gstructₛ L true _) x).
    destruct (papp_ex x) as (xb & [y xa] & ->). rewrite /= papp_sepr /=.
    have E := fields_pmeta_app (𝔅l:=𝔄 :: 𝔄la) xb (y -:: xa). rewrite /fields_pmeta in E |- *.
    rewrite E last_app /= last_cons.
    destruct la as [|𝔅' 𝔅l' lt' la']; simpl in Hf.
    - destruct xa. simpl. by rewrite IHK.
    - destruct xa as [y' xa']. simpl. rewrite last_cons. by destruct (last _).
  Qed.

  Lemma pm_valid_len_le (n n': nat) : n' ≤ n → pm_valid (PMLen n) → pm_valid (PMLen n').
  Proof. rewrite /pm_valid /int_in_range /=. lia. Qed.

  Lemma pm_valid_array_len n `{!ArrayLen n} : pm_valid (PMLen n).
  Proof. rewrite /pm_valid /int_in_range /=. pose proof (@array_len n _). lia. Qed.

  (** The evaluation of the place of the hole: the pointers of [K] are loaded from their cells
      (at the backend of their unions, [wp_ptr_bcellb_load]); a split at [EndLength] uses the
      metadata of the split slice ([pctx_mok K c]; [c]: the root has the metadata of its value
      [x], if the hole is not on a tail path of the root). *)
  Lemma pctx_obgown_pe_wp_gen {iv: bool} {o fv: bool} {𝔅 𝔄} E (K: pctx 𝔅 𝔄) bk n pm m x ζm q r0
      tπh Xh bkh tπ d g tid (l: thin_ptr) r (c: bool) (R: iProp Σ) (Φ: thin_ptr → ptr_meta → iProp Σ) :
    pe_nonval r → ↑naN ⊆ E → pctx_mok K c → pm = syn_pmeta (pctx_get K x) →
    bk_wf bk -∗ tail_vfacts c x l -∗
    pe_wp (pctx_mflag K false && c) E r (λ l0 pm0, ⌜l0 = l ∧
      (c → pm0 = syn_pmeta x ∧ (pctx_fat K true = false → pm_valid pm0))⌝ ∗ R) -∗
    pctx_obgownb bk o fv iv K n pm m x ζm q r0 tπh Xh bkh tπ d g tid l -∗
    (∀ pm', R -∗ pctx_obgownb bk o fv iv K n pm m x ζm q r0 tπh Xh bkh tπ d g tid l -∗
      Φ (pctx_thin_ptr K n x l) pm') -∗
    pe_wp false E (pctx_place K r) Φ.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n' ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in bk, iv, fv, m, x, q, r0, tπh, d, l, tπ, r, c, R |- *; intros Hr HE Hmok Hpg; iIntros "#BK #T";
      cbn [pctx_obgownb pctx_place pctx_thin_ptr pctx_mflag pctx_mokb pctx_fat pctx_get] in *.
    - iIntros "H Own C". iApply (pe_wp_flag_eq (false && c)); [done|].
      iApply (pe_wp_mono with "[Own C] H"). iIntros (lr pmr) "[[-> _] R]".
      iApply ("C" with "R Own").
    - destruct Hmok as [Hdc Hmok].
      rewrite (pctx_rpmeta_get (GPField L u lb K la) x pm) //.
      iIntros "H (%a & %b & %c' & %bs & Ht & Hf & SibA & Own & SibB & Pad) C".
      iDestruct (tail_vfacts_field L u 𝔄lb 𝔄f 𝔄la la x c l with "T") as "Tf".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ _ R with "BK Tf [H] Own [Ht Hf SibA SibB Pad C]");
        [by case_match|done|done|done|..].
      + destruct (u && hnilb la && bool_decide (syn_kind 𝔄f = MKVtable)) eqn:Ht.
        * (* The tail of a trait-object kind, at the offset computed from the metadata. *)
          have ? := Hdc I. subst c.
          destruct (pctx_field_pm L u la x true (syn_pmeta x) (λ _, eq_refl)) as [_ H2].
          destruct u; [|done]. destruct la as [|? ? ? ?]; [|done].
          apply andb_prop in Ht as [_ Hk%bool_decide_eq_true].
          rewrite /tail_vfacts bool_decide_true; [|cbn [syn_kind]; by rewrite fmap_app /= last_snoc].
          iDestruct "T" as "[#Vx %Hv]". cbn [pe_wp].
          iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite ?andb_true_r|].
          iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] R]".
          destruct (Hc I) as [-> Hpv].
          iDestruct (tail_step_tok E L 𝔄lb 𝔄f x l Hk Hv with "Vx") as "[$ (%al & %Ha & Tok)]".
          destruct Ha as (Ha0 & Har & Hoffset). iExists al. iSplit; [done|]. iFrame "Tok R".
          iPureIntro. rewrite Hoffset. split; [done|]. intros _. cbn [andb] in H2.
          rewrite Hk in H2. split; [by apply H2|]. done.
        * (* A field at a static offset. *)
          cbn [pe_wp].
          iDestruct (pe_wp_flag_eq _ ((pctx_mflag K false && (u && hnilb la && c)) &&
            bool_decide ((if u && hnilb la then syn_kind 𝔄f else MKThin) ≠ MKThin)) with "H") as "H".
          { clear IH. destruct (pctx_mflag K false), c, (u && hnilb la); simpl;
              rewrite ?andb_true_r ?andb_false_r; try done; by rewrite bool_decide_false. }
          iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] R]". iFrame "R".
          destruct (pctx_field_pm L u la x c pmr (λ h, proj1 (Hc h))) as [H1 H2]. iPureIntro. split.
          { intros Hm. apply H1. revert Hm. destruct (pctx_mflag K false); simpl; tauto. }
          split; [by rewrite (struct_goffset_field_static L u 𝔄lb 𝔄f 𝔄la la PMThin (syn_pmeta x))|].
          intros Hc'. split; [by apply H2|].
          intros Hf. destruct (if u && hnilb la then syn_kind 𝔄f else MKThin); [exact I| |];
            (refine (proj2 (Hc _) _); [revert Hc'; clear IH; destruct u, (hnilb la), c; naive_solver|];
             by rewrite Hf andb_false_r).
      + iIntros (pm') "R Own". iApply ("C" with "R"). iExists a, b, c', bs. iFrame.
    - rewrite (pctx_rpmeta_get K x.2 pm) //.
      iIntros "H (%tπ' & Pt & %Hvr & #Vp & Fr & %Hd & %Hpin & %Hpin2 & %Hmp & Own) C".
      have Hok := proj2 (oroot_ok_m _ _) Hvr.
      iApply (IH _ _ [] _ _ _ _ _ _ _ _ _ true
        (R ∗ ptr_bcellb bk l x.1.1 (syn_pmeta x.2) tπ)%I with "[] [] [H Pt] Own [Fr C]");
        [done|done|done|done|..].
      + iApply bk_wf_nil.
      + iApply (tail_vfacts_intro with "Vp"). exact (proj1 Hok).
      + rewrite pe_wp_deref_nl //.
        iApply (pe_wp_mono with "[Pt] H"). iIntros (lr pmr) "[[-> _] R]".
        iApply (wp_wand with "[Pt]"); [iApply (wp_ptr_bcellb_load with "BK Pt"); [done|by apply Hvr]|].
        iIntros (w) "[-> Pt]". iExists x.1.1, _. iSplit; [iPureIntro; split; [done|by apply Hvr]|].
        iApply (pe_dokm_intro with "[]").
        { iApply pe_dokm_own. iApply (vptr_okm_dok with "Vp"); [by apply Hvr|by eapply syn_msize_tvalid, (proj1 Hvr)]. }
        iFrame. iPureIntro. split; [done|]. intros _. split; [done|]. intros _.
        destruct Hvr as (_ & [Hs|(_ & ? & _)] & _); [by rewrite syn_pmeta_sized|done].
      + iIntros (pm') "[R Pt] Own". iApply ("C" with "R"). iExists tπ'. by iFrame "∗#".
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|by iIntros "_ []"].
      iIntros "H (%b1 & %b2 & %tπ' & Ht & Rest & Own) C". rewrite /psum_proj_or Hy.
      rewrite /psum_proj_or Hy in Hpg.
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ false with "BK [] [H] Own [Ht Rest C]"); [done|done|done|done|..].
      + iApply tail_vfacts_false.
      + rewrite andb_false_r. cbn [pe_wp].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] R]". pe_fin.
      + iIntros (pm') "R Own". iApply ("C" with "R"). iExists b1, b2, tπ'. iFrame.
    - by iIntros "_ []".
    - by iIntros "_ []".
    - by iIntros "_ []".
    - (* the left part of a slice: the metadata of the split slice at [EndLength] *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H (%Hp & %t1 & %t2 & Ht & Own & Sib) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ c R with "BK [] [H] Own [Ht Sib C]"); [done|done|done|done|..].
      + by iApply tail_vfacts_nvt.
      + cbn [pe_wp]. iSplitR; [by iPureIntro|]. iApply (pe_wp_flag_eq (pctx_mflag K false && px_end px && c));
          [destruct (pctx_mflag K false), (px_end px), c; (clear IH; naive_solver)|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] R]". iFrame "R".
        destruct Hp as (Hok & Hle & _). iPureIntro. split; [done|].
        destruct c.
        * destruct (Hc I) as [-> Hv]. specialize (Hv eq_refl).
          split; [intros _; by exists (length x)|].
          split; [done|]. intros _. simpl. rewrite length_take_le //. split; [done|]. intros _.
          apply (pm_valid_len_le (length x)); [done|exact Hv].
        * destruct (pctx_mflag K false && px_end px) eqn:Hmx.
          { exfalso. apply andb_prop in Hmx as [Hm Hx].
            rewrite (pctx_mflag_mono K false Hm) Hx in He. by have := He eq_refl. }
          split; [by destruct (pctx_mflag K false)|]. split; [done|by intros []].
      + iIntros (pm') "R Own". iApply ("C" with "R"). iSplit; [done|]. iExists t1, t2. by iFrame.
    - (* the right part of a slice *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H (%Hp & %t1 & %t2 & Ht & Hl & Sib & Own) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ c R with "BK [] [H] Own [Ht Hl Sib C]"); [done|done|done|done|..].
      + by iApply tail_vfacts_nvt.
      + cbn [pe_wp]. iSplitR; [by iPureIntro|]. iApply (pe_wp_flag_eq ((pctx_mflag K false || px_end px) && c)).
        { destruct (pctx_mflag K false), (px_end px) eqn:Hend, c; try (clear IH; naive_solver).
          all: by have := He eq_refl. }
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] R]". iFrame "R".
        destruct Hp as (Hok & Hle & _).
        destruct c.
        * destruct (Hc I) as [-> Hv]. specialize (Hv eq_refl). simpl. iPureIntro.
          split; [done|]. split; [intros _; by exists (length x)|]. split; [done|].
          intros _. rewrite length_drop. split; [done|]. intros _.
          apply (pm_valid_len_le (length x)); [lia|exact Hv].
        * destruct (px_end px) eqn:Hend; [by have := He eq_refl|].
          iPureIntro. split; [done|]. split; [by destruct (pctx_mflag K false)|].
          split; [|by intros []].
          destruct pmr as [|nn|]; simpl;
            [rewrite (px_len_nend px 0 (length x) Hend)|rewrite (px_len_nend px nn (length x) Hend)
            |rewrite (px_len_nend px 0 (length x) Hend)]; done.
      + iIntros (pm') "R Own". iApply ("C" with "R"). iSplit; [done|]. iExists t1, t2. by iFrame.
    - iIntros "H (%Hp & %t1 & Ht & Own) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ false with "BK [] [H] Own [Ht C]"); [done|done|done|done|..].
      + iApply tail_vfacts_false.
      + rewrite andb_false_r. cbn [pe_wp]. iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] R]". pe_fin.
      + iIntros (pm') "R Own". iApply ("C" with "R"). iSplit; [done|]. iExists t1. by iFrame.
    - iIntros "H (%Hp & Own & Pad) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ true R with "BK [] [H] Own [Pad C]"); [done|done|done|done|..].
      + by iApply tail_vfacts_nvt.
      + cbn [pe_wp].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] R]". iFrame "R".
        iPureIntro. split; [done|]. intros _. rewrite /= length_array_to_list.
        split; [done|]. intros _. by apply pm_valid_array_len.
      + iIntros (pm') "R Own". iApply ("C" with "R"). by iFrame.
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|by iIntros "_ []"].
      rewrite /union_get Hy. rewrite /union_get Hy in Hpg.
      iIntros "H (Hp & Ha & %γ & %fbs & %tπs & Hpu & %Hγ & #Sto & Sl & Sibs & Own) C".
      iAssert (bk_wf (γ :: bk)) as "#BKγ"; [by iFrame "Sto BK"|].
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ false with "BKγ [] [H] Own [Hp Ha Hpu Sto Sl Sibs C]");
        [done|done|done|done|..].
      + iApply tail_vfacts_false.
      + rewrite andb_false_r. cbn [pe_wp]. iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] R]". pe_fin.
      + iIntros (pm') "R Own". iApply ("C" with "R"). iFrame "Hp Ha". iExists γ, fbs, tπs. by iFrame "∗#%".
    - iIntros "H (Tok & Own) C".
      iApply (IH with "BK T H Own [Tok C]"); [done|done|done|done|].
      iIntros (pm') "R Own". iApply ("C" with "R"). by iFrame.
    - iIntros "H (%Hp & Own) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ false with "BK [] [H] Own [C]"); [done|done|done|done|..].
      + iApply tail_vfacts_false.
      + rewrite andb_false_r. cbn [pe_wp]. iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] R]". pe_fin.
      + iIntros (pm') "R Own". iApply ("C" with "R"). by iFrame.
    - destruct Hmok as (Hc0 & Hend & Hcl & Hmok). subst c.
      iIntros "H (%Hp & %tπs & %tπk & %Htk & %Htπ & %Hsl & Sibs & Own) C".
      iApply (IH _ _ _ _ _ _ _ _ _ _ _ _ false with "BK [] [H] Own [Sibs C]"); [done|done|done|done|..].
      + iApply tail_vfacts_false.
      + rewrite andb_false_r. cbn [pe_wp]. iSplitR; [by iPureIntro|].
        iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite Hend|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] R]". destruct (Hc I) as [-> _].
        iSplit; [iPureIntro; by destruct Hp|]. iSplit; [iPureIntro; exists (length x); by destruct Hp|]. pe_fin.
      + iIntros (pm') "R Own". iApply ("C" with "R"). iSplit; [done|]. iExists tπs, tπk.
        iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. iFrame.
  Qed.

  Lemma pctx_obgown_pe_wp {iv: bool} {o fv: bool} {𝔅 𝔄} E (K: pctx 𝔅 𝔄) bk n pm m x ζm q r0 tπh Xh bkh tπ
      d g tid (l: thin_ptr) r (R: iProp Σ) (Φ: thin_ptr → ptr_meta → iProp Σ) :
    pe_nonval r → ↑naN ⊆ E → pctx_mok K false → pm = syn_pmeta (pctx_get K x) →
    bk_wf bk -∗
    pe_wp false E r (λ l0 _, ⌜l0 = l⌝ ∗ R) -∗
    pctx_obgownb bk o fv iv K n pm m x ζm q r0 tπh Xh bkh tπ d g tid l -∗
    (∀ pm', R -∗ pctx_obgownb bk o fv iv K n pm m x ζm q r0 tπh Xh bkh tπ d g tid l -∗
      Φ (pctx_thin_ptr K n x l) pm') -∗
    pe_wp false E (pctx_place K r) Φ.
  Proof.
    iIntros (Hr HE Hmok Hpg) "BK H". iApply (pctx_obgown_pe_wp_gen with "BK [] [H]"); [done..| |].
    { iApply tail_vfacts_false. }
    rewrite andb_false_r. iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[-> $]". done.
  Qed.

  (** A hole without byte prophecies (e.g. a pointer) keeps its tree. *)
  Lemma hole_cond_nomask {𝔅} (r r': prfn 𝔅) tπh :
    (∀ n π, prfn_bmask r n π = replicate n None) → (∀ n π, prfn_bmask r' n π = replicate n None) →
    hole_cond None r r' tπh tπh.
  Proof.
    intros Hr Hr'. split; [|apply hole_rpin_same]. left. intros π. rewrite Hr Hr' bover_none. split; [done|].
    intros j b Hj. apply lookup_replicate in Hj as [? _]. done.
  Qed.

End pctx_tree.
