(** * The byte observation of a node (see [design_docs/byte-prophecies.md])

  The node of a compound place in [Uniq] mode is at a byte tree [tπ] ([ltype_bown]); its
  closers ([cpd_rebody] & co.) need the observation
  [⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩] of the new contents. It holds
  ([ltype_bown_obs]) for the refinements whose unblocked leaves are at
  their current values ([lty_rok], e.g. [lty_rfn], [lty_rok_rfn]; preserved by plugging,
  [lty_rok_plug]), given the metadata observation of the root ([prfn_mobs]); the metadata
  observations of the pointees of the pointer nodes come from the pointees themselves
  ([ltype_own_uniq_mobs], [ltype_own_fat_mobs]). *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.typing Require Export type ltype lpath.
From lrust.typing Require Import uniq_util bytes_exact pbrel_nodes bytes_layout.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The size of a value of a type that has no value-dependent size. *)
Lemma syn_vbsize_enum EL 𝔅l (x: ~~ (enumₛ EL 𝔅l)) : syn_vbsize x = syn_bsize (enumₛ EL 𝔅l).
Proof. done. Qed.
Lemma syn_vbsize_union UL 𝔅l (x: ~~ (unionₛ UL 𝔅l)) : syn_vbsize x = syn_bsize (unionₛ UL 𝔅l).
Proof. done. Qed.
Lemma syn_vbsize_struct L 𝔅l (x: ~~ (structₛ L 𝔅l)) : syn_vbsize x = syn_bsize (structₛ L 𝔅l).
Proof. done. Qed.

(** * Pure lemmas on [pbrel] of composed bytes *)

Lemma pbrel_slice_app {𝔅} (xs ys: list 𝔅) f1 f2 :
  pbrel (xs: sliceₛ 𝔅) f1 → pbrel (ys: sliceₛ 𝔅) f2 → pbrel (xs ++ ys : sliceₛ 𝔅) (f1 ++ f2).
Proof.
  intros [Hl1 H1] [Hl2 H2].
  change (length f1 = length xs * syn_bsize 𝔅)%nat in Hl1.
  change (length f2 = length ys * syn_bsize 𝔅)%nat in Hl2.
  split.
  { change (length (f1 ++ f2) = length (xs ++ ys) * syn_bsize 𝔅)%nat.
    rewrite !length_app Hl1 Hl2. lia. }
  intros j v Hj. change ((xs ++ ys) !! j = Some v) in Hj.
  destruct (decide (j < length xs)%nat) as [Hlt|Hge].
  - rewrite lookup_app_l // in Hj. rewrite list_slice_app_le; [by apply H1|]. rewrite Hl1. nia.
  - rewrite lookup_app_r in Hj; [|lia]. rewrite list_slice_app_ge; [|rewrite Hl1; nia].
    rewrite Hl1 (_: (j * syn_bsize 𝔅 - length xs * syn_bsize 𝔅 =
      (j - length xs) * syn_bsize 𝔅)%nat); [by apply H2|nia].
Qed.

Lemma pbrel_slice_concat_len {𝔅} (vs: list 𝔅) fbss :
  Forall2 pbrel vs fbss → Forall (λ l, length l = syn_bsize 𝔅) fbss →
  pbrel (vs: sliceₛ 𝔅) (concat fbss).
Proof.
  intros Hr Hl. split.
  - rewrite (length_concat_uniform _ _ Hl). by rewrite (Forall2_length _ _ _ Hr).
  - intros j v Hj. destruct (Forall2_lookup_l _ _ _ _ _ Hr Hj) as (fb & Hfb & Hv).
    by rewrite (list_slice_concat_uniform _ _ _ _ Hl Hfb).
Qed.

Lemma pbrel_gstruct_fill_sized L u 𝔄l (v: gstructₛ L u 𝔄l) fbss bs :
  Forall (λ 𝔄, Sized 𝔄) (if u then removelast 𝔄l else 𝔄l) →
  (u → ∀ 𝔗, last 𝔄l = Some 𝔗 → pbrel_vlen_ok 𝔗) →
  length bs = (if u then mty_size (lm_vmty (syn_meta (gstructₛ L u 𝔄l)) (sem_pmeta v))
    else struct_size L 𝔄l) →
  pbrels v fbss →
  pbrel v (fill_fields (zip (struct_goffsets L u 𝔄l (sem_pmeta v)) fbss) (inr <$> bs)).
Proof.
  destruct u; last first.
  { intros Hs _ Hbs Hr. by apply pbrel_struct_fill. }
  revert v fbss. induction 𝔄l as [|𝔗 𝔄l _] using rev_ind; intros v fbss Hs Ht Hbs Hr.
  - destruct fbss; [|done]. rewrite /struct_goffsets /tstruct_goffsets /=.
    rewrite zip_with_nil_r. split; [rewrite length_fmap Hbs; done|]. split; [|done].
    intros i fb Hi _. rewrite list_lookup_fmap in Hi. destruct (bs !! i); simplify_eq/=.
    by eexists.
  - rewrite removelast_last in Hs.
    have Hlen := pbrels_length v fbss Hr. rewrite length_app /= in Hlen.
    destruct (exists_last (l:=fbss)) as (fbss' & fbst & ->); [by intros ->; simpl in Hlen; lia|].
    have Hl := Ht I 𝔗 (last_snoc _ _).
    apply (pbrel_tstruct_fill L 𝔄l 𝔗 v fbss' fbst bs); [done|done| |done].
    have [_ Hpt] := pbrels_snoc v fbss' fbst Hs Hr. by apply Hl.
Qed.

(** A struct with a tail, at a metadata [pm] of its value that is that of its refinement: its
    denotation is related to the bytes of its fields at their offsets as by
    [pbrel_gstruct_fill_sized]. *)
Lemma pbrel_tstruct_fill_den L 𝔄l (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (ts: list btree) bs π pm :
  Forall (λ 𝔄, Sized 𝔄) (removelast 𝔄l) →
  (∀ 𝔗, last 𝔄l = Some 𝔗 → pbrel_vlen_ok 𝔗) →
  sem_pmeta (prfn_den (𝔄:=tstructₛ L 𝔄l) (inr rs) π) = pm →
  length bs = mty_size (lm_vmty (syn_meta (tstructₛ L 𝔄l)) pm) →
  pbrels (pmap (G:=proph_interp_of_syn_type) (λ X r, prfn_den (𝔄:=X) r π) rs) (bt_bytes <$> ts) →
  pbrel (prfn_den (𝔄:=tstructₛ L 𝔄l) (inr rs) π)
    (fill_fields (zip (tstruct_goffsets L 𝔄l pm) (bt_bytes <$> ts)) (inr <$> bs)).
Proof.
  intros Hs Ht <- Hbs Hr. apply (pbrel_gstruct_fill_sized L true); [done|done|exact Hbs|exact Hr].
Qed.

Lemma pfields_parray_lookup {𝔄} n (P: ∀ 𝔄: syn_type, 𝔄 → list fbyte → Prop) fs fbs
    (v: plist proph_interp_of_syn_type (replicate n 𝔄)) j f y :
  pfields P fs fbs v → fs !! j = Some f → parray_to_list v !! j = Some y →
  P 𝔄 y (list_slice f.1 (mty_size f.2) fbs).
Proof.
  revert fs j v. induction n as [|n IH]; intros fs j v; [by destruct v|].
  destruct v as [y0 v], fs as [|f0 fs]; [done|]. simpl. intros [H0 H].
  destruct j as [|j]; simpl; [by intros [= <-] [= <-]|]. intros Hf Hy. by apply (IH fs j v).
Qed.

(** An array related to its bytes, as the slice of its elements. *)
Lemma pbrel_slice_of_array {𝔄} n (v: arrayₛ n 𝔄) fbs :
  pbrel v fbs → pbrel (parray_to_list v : sliceₛ 𝔄) fbs.
Proof.
  rewrite pbrel_gstruct.
  change (lm_vmty (syn_meta (arrayₛ n 𝔄)) (sem_pmeta v)) with (syn_mty (arrayₛ n 𝔄)).
  rewrite syn_mty_struct. intros (Hl & _ & Hf). split.
  - by rewrite length_parray_to_list Hl -syn_bsize_struct syn_bsize_array.
  - intros j y Hy. have Hjn : j < n by rewrite -(length_parray_to_list v); eapply lookup_lt_Some.
    have Hfj : struct_fields (array_lay n 𝔄) (replicate n 𝔄) !! j = Some ((j * syn_bsize 𝔄)%nat, syn_mty 𝔄).
    { rewrite /struct_fields lookup_zip_with struct_offsets_array lookup_array_offsets // /=.
      rewrite list_lookup_fmap lookup_replicate_2 //. }
    exact (pfields_parray_lookup _ _ _ _ _ _ _ _ Hf Hfj Hy).
Qed.

(** The array refinement of element refinements that are its own elements has a byte prophecy
    no longer than the array. *)
Lemma arr_join_fit {𝔄} k sh (w: ~~(arrayₛ k 𝔄)) (es: list (prfn 𝔄)) :
  arr_split (arr_join k sh w es) = es → prfn_fit (arr_join k sh w es).
Proof.
  enough (Hp : arr_split (arr_join k RSProph w es) = es → prfn_fit (arr_join k RSProph w es)).
  { destruct sh; try done. cbn [arr_join] in Hp |- *. destruct (prfns_in es); [done|exact Hp]. }
  intros Hes π. cbn [prfn_fit arr_join].
  have Hall : Forall (λ e, length (prfn_fb e π) ≤ syn_bsize 𝔄) es.
  { rewrite -Hes. apply Forall_lookup=> j e. rewrite /arr_split list_lookup_imap.
    destruct (array_to_list _ !! j); [|done]. intros [= <-]. simpl. rewrite /fb_chunk length_take. lia. }
  have Hl : length es = k by rewrite -Hes length_arr_split.
  rewrite (_: ∀ x: ~~(arrayₛ k 𝔄), syn_vbsize x = syn_bsize (arrayₛ k 𝔄)); [|done].
  rewrite syn_bsize_array -Hl. clear Hes Hl. induction Hall as [|e es He _ IH]; [simpl; lia|].
  rewrite fmap_cons /= length_app. lia.
Qed.

Section lty_rok.
  Context `{!typeG Σ}.

  (** The unblocked leaves (by the pattern [p]) of a refinement [r] of [lt] are at their
      current values ([PlaceIn]); blocked leaves and the refinements at which a node is
      [False] are free. *)
  Definition leaf_rok {𝔄} (p: lpat) (r: prfn 𝔄) : Prop :=
    match p with PatUniqBlocked _ => True | _ => ∃ x, r = inl (PlaceIn x) end.

  Fixpoint lty_rok {𝔄} (lt: lty 𝔄) (p: lpat) {struct lt} : prfn 𝔄 → Prop :=
    match lt in lty 𝔄 return prfn 𝔄 → Prop with
    | OfTy _ => leaf_rok p
    | UniqBlocked _ _ => leaf_rok p
    | UniqLty lt' _ => λ r, match r with inl _ => True | inr (_, r', _) => lty_rok lt' (pat_uniq p) r' end
    | OwnPtrLty _ lt' => λ r, match r with inl _ => True | inr (_, r') => lty_rok lt' (pat_own p) r' end
    | GStructLty _ _ lts => λ r, match r with
        | inl _ => True
        | inr rs => (fix go {𝔅l} (lts: hlist lty 𝔅l) (ps: list lpat) :
              plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop :=
            match lts in hlist _ 𝔅l return plist (λ 𝔅, prfn 𝔅) 𝔅l → Prop with
            | +[] => λ _, True
            | lt' +:: lts' => λ rs, lty_rok lt' (default PatLeaf (head ps)) (phd rs) ∧
                go lts' (tail ps) (ptl rs)
            end) _ lts (pat_struct p) rs
        end
    | ShrBlocked lt' _ => if lty_ofty lt' then leaf_rok p else lty_rok lt' (pat_shr p)
    | SumLty _ _ i lt' => λ r, match r with
        | inl _ => True
        | inr s => match psum_proj i s with Some r' => lty_rok lt' (pat_sum p) r' | None => True end
        end
    | ShrLty _ _ => leaf_rok p
    | OfRes _ => λ r, ∃ x, r = inl (PlaceIn x)
    | ResUniqLty _ _ => λ _, True
    | Moved _ | DropBlocked _ _ | MaybeMoved _ _ => λ r, ∃ x, r = inl (PlaceIn x)
    | SliceLty lt' => λ r, match r with
        | inl _ => True
        | inr es => ∀ j e, es !! j = Some e → lty_rok lt' (pat_nth p 0) e
        end
    | SliceAtLty lt' px lt_x => λ r, match r with
        | inl _ => True
        | inr es => ∀ j e, es !! j = Some e → if decide (j = px_len px 0)
            then lty_rok lt_x (pat_nth p 1) e else lty_rok lt' (pat_nth p 0) e
        end
    | ArrayLty n lt' => λ r, match r with
        | inl _ => True
        | inr es => ∀ j e, take n es !! j = Some e → lty_rok lt' (pat_nth p j) e
        end
    | ConcatLty lt1 lt2 px => λ r, match r with
        | inl _ => True
        | inr es => lty_rpshape lt1 → lty_rpshape lt2 →
            lty_rok lt1 (pat_nth p 0) (slice_join (lty_rshape lt1) (take (px_len px (length es)) es)) ∧
            lty_rok lt2 (pat_nth p 1) (slice_join (lty_rshape lt2) (drop (px_len px (length es)) es))
        end
    | AsSliceLty _ _ lt' => λ r, match r with
        | inl _ => True
        | inr rs => lty_rsshape lt' → lty_rok lt' (pat_nth p 0) (inr (parray_to_list rs))
        end
    | UnionLty _ _ lts => λ r, match r with
        | inl _ => True
        | inr (_, rs) => ∀ j,
            match hmap (G:=λ 𝔅, option (lpat → prfn 𝔅 → Prop))
                (λ _ ol, match ol with Some lt => Some (lty_rok lt) | None => None end) lts +!! j,
              rs -!! j with
            | Some f, Some r' => f (pat_nth (pat_sum p) j) r'
            | _, _ => True
            end
        end

    | OpenedLty lt' _ _ _ => lty_rok lt' (pat_opened p)
    | AsArrayLty k _ w lt' => λ r, match r with
        | inl _ => True
        | inr es => length es = k → lty_rok lt' (pat_nth p 0) (arr_join k (lty_rshape lt') w es)
        end
    | SumAnyLty _ lts => λ r, match r with
        | inl _ => True
        | inr s => let 'xinj j r' := to_xsum s in
            (hmap (λ _ lt, lty_rok lt) lts +!! j) (pat_nth (pat_sum p) j) r'
        end
    end.

  Fixpoint ltys_rok {𝔄l} (lts: hlist lty 𝔄l) (ps: list lpat) : plist (λ 𝔅, prfn 𝔅) 𝔄l → Prop :=
    match lts in hlist _ 𝔄l return plist (λ 𝔅, prfn 𝔅) 𝔄l → Prop with
    | +[] => λ _, True
    | lt' +:: lts' => λ rs, lty_rok lt' (default PatLeaf (head ps)) (phd rs) ∧
        ltys_rok lts' (tail ps) (ptl rs)
    end.

  Lemma lty_rok_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) p rc rs :
    lty_rok (UnionLty UL tyl lts) p (inr (rc, rs)) ↔
      ∀ j lt r', lts +!! j = Some lt → rs -!! j = Some r' → lty_rok lt (pat_nth (pat_sum p) j) r'.
  Proof.
    cbn [lty_rok]. split.
    - intros H j lt r' Hl Hr. have := H j. by rewrite hmap_hlookup Hl Hr.
    - intros H j. rewrite hmap_hlookup.
      destruct (lts +!! j) as [lt|] eqn:Hl; [|done]. destruct (rs -!! j) as [r'|] eqn:Hr; [|done].
      by apply H.
  Qed.

  Lemma lty_rok_struct {𝔄l} L u (lts: hlist lty 𝔄l) p rs :
    lty_rok (GStructLty L u lts) p (inr rs) ↔ ltys_rok lts (pat_struct p) rs.
  Proof.
    cbn [lty_rok]. generalize (pat_struct p). induction lts; intros ps; simpl; [done|].
    by rewrite IHlts.
  Qed.

  Lemma ltys_rok_app {𝔄l 𝔅l} (lts: hlist lty 𝔄l) (lts': hlist lty 𝔅l) ps ps' rs rs' :
    length ps = length 𝔄l → ltys_rok lts ps rs → ltys_rok lts' ps' rs' →
    ltys_rok (lts h++ lts') (ps ++ ps') (papp rs rs').
  Proof.
    revert ps. induction lts as [|?? lt lts IH]; intros ps Hl H H'.
    - destruct ps; [done|]. simpl in Hl. lia.
    - destruct ps as [|p0 ps]; [simpl in Hl; lia|]. destruct rs as [r rs]. destruct H as [H1 H2].
      split; [done|]. apply IH; [simpl in Hl; lia|done|done].
  Qed.

  Lemma length_hcmap_pat {𝔄l} (lts: hlist lty 𝔄l) :
    length (hcmap (λ _ lt, lty_pat lt) lts) = length 𝔄l.
  Proof. induction lts; simpl; [done|]. by rewrite IHlts. Qed.

  Lemma lty_rok_in {𝔄} (lt: lty 𝔄) p x : lty_rok lt p (inl (PlaceIn x)).
  Proof.
    revert p. induction 𝔄, lt using lty_ind'; intros p; simpl; try done; try (by eexists);
      try (by apply IHlt); try (case_match; [|by apply IHlt]); destruct p; simpl; try done;
      by eexists.
  Qed.

  (** The split of a concatenation of two lists of the lengths of the parts. *)
  (** The length of a split list [L1 ++ L2] in the argument of [px_len], from the lengths
      [H1], [H2] of its parts, as [length x]. *)
  Lemma length_app_min_sub {A} (l1 l2: list A) n m :
    length l1 = n `min` m → length l2 = m - n → length (l1 ++ l2) = m.
  Proof. rewrite length_app. lia. Qed.

  Local Ltac px_len_app H1 H2 x :=
    match goal with |- context [px_len ?px (@length ?A (?L1 ++ ?L2))] =>
      let H := fresh "Hlen" in
      assert (H: @length A (L1 ++ L2) = length x)
        by (eapply length_app_min_sub; [exact H1|exact H2]);
      rewrite H; clear H end.

  Lemma take_drop_split {A} n (l1 l2: list A) m :
    length l1 = n `min` m → length l2 = m - n →
    take n (l1 ++ l2) = l1 ∧ drop n (l1 ++ l2) = l2.
  Proof.
    intros H1 H2. destruct (decide (length l1 = n)) as [E|E].
    - by rewrite take_app_length' // drop_app_length'.
    - destruct l2 as [|e l2]; [|simpl in H2; lia].
      rewrite app_nil_r take_ge ?drop_ge; [done|lia|lia].
  Qed.

  (** A place type of the shape of a blocked leaf accepts a current value. *)
  Lemma lty_rok_blk_in {𝔄} (lt: lty 𝔄) p x : lty_rshape lt = RSBlk → lty_rok lt p (inl (PlaceIn x)).
  Proof.
    revert p.
    induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|
      𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros p; simpl; try done; intros Hb.
    - destruct p; try done; by eexists.
    - destruct (lty_ofty ltc); [destruct p; try done; by eexists|by apply IHc].
    - by apply IHo.
  Qed.

  (** The array refinement recovered from the element refinements of an array refinement
      ([arr_join_split]; an empty array of the shape of a blocked leaf at a current value). *)
  Lemma lty_rok_arr_join {𝔄} k (w: ~~(arrayₛ k 𝔄)) (lt: lty (arrayₛ k 𝔄)) p r :
    prfn_lshape lt r → lty_rok lt p r → lty_rok lt p (arr_join k (lty_rshape lt) w (arr_split r)).
  Proof.
    intros Hsh Hr.
    have [[Hb Hk]|Hn] : (lty_rshape lt = RSBlk ∧ k = 0) ∨ ¬ (lty_rshape lt = RSBlk ∧ k = 0).
    { destruct (lty_rshape lt), k; first [by left|right; by intros []]. }
    - subst k. rewrite Hb. destruct (arr_split r) eqn:E; [|by have := length_arr_split r; rewrite E].
      apply lty_rok_blk_in, Hb.
    - rewrite arr_join_split //; [apply lty_rshape_array|]. intros Hb. destruct k; [|lia].
      exfalso. by apply Hn.
  Qed.

  Lemma lty_rok_rfn {𝔄} (lt: lty 𝔄) x ζm q : lty_rok lt (lty_pat lt) (lty_rfn lt x ζm q).
  Proof.
    revert x q.
    induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|
      𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros x q; try (by eexists); try done;
      try (simpl; destruct (lty_ofty_case ltc) as [[ty ->]|Hn]; [by eexists|rewrite Hn; apply IHc]).
    - apply IH.
    - apply IH.
    - rewrite lty_rfn_struct lty_rok_struct /=. generalize 0%nat. revert x.
      induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [done|].
      intros [y x] j. split; [apply Hlt|apply IH'].
    - simpl. destruct (psum_proj i x); [|done]. rewrite /prfn_sum psum_proj_pinj. apply IH.
    - simpl. intros j e Hj. rewrite list_lookup_imap in Hj.
      apply fmap_Some in Hj as (y & _ & ->). apply IHe.
    - simpl. intros j e Hj. have Hjn : (j < n)%nat.
      { apply lookup_lt_Some in Hj. rewrite length_take in Hj. lia. }
      rewrite /pat_nth /= lookup_replicate_2 //=.
      rewrite lookup_take // in Hj. apply lookup_app_Some in Hj as [Hj|[_ Hj]].
      + apply elem_of_list_lookup_2 in Hj. revert Hj. rewrite elem_of_lookup_imap.
        intros (j' & y & -> & _). apply IH.
      + apply elem_of_list_lookup_2 in Hj. revert Hj. rewrite elem_of_list_fmap.
        intros (y & -> & _). apply lty_rok_in.
    - simpl. intros H1 H2.
      have R1 := IH1 (take (px_len px (length x)) x) (false :: q).
      have R2 := IH2 (drop (px_len px (length x)) x) (false :: true :: q).
      have Hl1 := length_lty_rfn_rpshape lt1 (take (px_len px (length x)) x) ζm (false :: q) H1.
      have Hl2 := length_lty_rfn_rpshape lt2 (drop (px_len px (length x)) x) ζm (false :: true :: q) H2.
      rewrite length_take in Hl1. rewrite length_drop in Hl2.
      px_len_app Hl1 Hl2 x.
      destruct (take_drop_split (px_len px (length x)) _ _ _ Hl1 Hl2) as [E1 E2].
      rewrite E1 E2 !lty_rfn_rpshape_join //.
    - simpl. intros H.
      have R := IH (array_to_list x) (false :: q). rewrite (lty_rfn_rsshape lt) // in R.
      rewrite parray_to_list_set //. rewrite length_lty_rfn_rsshape //. apply length_parray_to_list.
    - rewrite lty_rfn_union. case_decide; [|by rewrite /prfn_dummy]. apply lty_rok_union. intros j lt' r' Hl Hr.
      rewrite uentries_rfn_lookup Hl in Hr. case_match; [|done]. injection Hr as <-.
      rewrite /pat_nth /= hcmap_lookup Hl /=. exact (HForall_hlookup _ _ j IH lt' Hl _ _).
    - apply IHo.
    - simpl. rewrite length_arr_rfn. intros Hl. rewrite arr_rfn_len //.
      apply lty_rok_arr_join; [apply lty_rfn_lshape|apply IHa].
    - simpl. destruct (to_xsum x) as [j y]. rewrite /prfn_sum to_xsum_pinj !hmap_hlookup (pat_nth_sumany (EL:=ELs)).
      apply (HForall_hlookup _ _ j IHs).
    - simpl. intros j e Hj. rewrite list_lookup_imap in Hj.
      apply fmap_Some in Hj as (y & _ & ->). case_decide; [apply IHX|apply IHS].
  Qed.

  Lemma ltys_rok_fields_rfn {𝔄l} (lts: hlist lty 𝔄l) ζm q j x :
    ltys_rok lts (hcmap (λ _ lt, lty_pat lt) lts) (fields_rfn ζm q lts j x).
  Proof.
    induction lts as [|𝔄 𝔄l lt lts IH] in j, x |- *; [done|]. destruct x as [y x].
    split; [apply lty_rok_rfn|apply IH].
  Qed.

  Lemma pctx_rfn_slen {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) xs ζm q r :
    pctx_sstep K → pctx_swf K →
    pctx_rfn K xs ζm q r = inr (prfn_list (pctx_rfn K xs ζm q r)) ∧
    length (prfn_list (pctx_rfn K xs ζm q r)) = @length (~~ 𝔄) xs.
  Proof. intros H1 H2. exact (lrust.typing.lpath.pctx_rfn_slen_gen K H1 H2 xs ζm q r). Qed.

  (** Plugging (the slice steps must be well-formed, [pctx_swf], so that the parts of a split
      slice have the lengths of the split). *)
  Lemma lty_rok_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt p r x ζm q :
    pctx_swf K → prfn_lshape lt r → lty_rok lt p r →
    lty_rok (pctx_plug K lt) (pctx_pat K p) (pctx_rfn K x ζm q r).
  Proof.
    intros Hw Hlsh. revert x q Hw. induction K; intros x q Hw Hr; try done.
    - cbn [pctx_plug pctx_rfn pctx_pat]. rewrite lty_rok_struct /=.
      apply ltys_rok_app; [apply length_hcmap_pat|apply ltys_rok_fields_rfn|].
      split; [by apply IHK|apply ltys_rok_fields_rfn].
    - simpl in Hw |- *. by apply IHK.
    - simpl in Hw |- *. destruct (psum_proj i x); [|done]. rewrite /prfn_sum psum_proj_pinj.
      by apply IHK.
    - simpl in Hw |- *. by apply IHK.
    - simpl. by eexists.
    - simpl in Hw |- *. destruct Hw as (Hs & Hsh & Hw). intros H1 H2.
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (false :: q) r Hs Hw) as [HA HlA].
      have R1 := IHK lt r Hlsh (take (px_len px (length x)) x) (false :: q) Hw Hr.
      have Hr2 := lty_rok_rfn r0 (drop (px_len px (length x)) x) ζm (false :: true :: q).
      have Hl2 := length_lty_rfn_pshape r0 (drop (px_len px (length x)) x) ζm (false :: true :: q) Hsh.
      rewrite length_take in HlA. rewrite length_drop in Hl2.
      px_len_app HlA Hl2 x.
      destruct (take_drop_split (px_len px (length x)) _ _ _ HlA Hl2) as [E1 E2].
      rewrite E1 E2 lty_rfn_pshape_join // (pctx_sstep_rshape K lt Hs) /= -HA.
      split; [exact R1|exact Hr2].
    - simpl in Hw |- *. destruct Hw as (Hsh & Hs & Hw). intros H1 H2.
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (false :: true :: q) r Hs Hw) as [HA HlA].
      have R2 := IHK lt r Hlsh (drop (px_len px (length x)) x) (false :: true :: q) Hw Hr.
      have Hr1 := lty_rok_rfn l (take (px_len px (length x)) x) ζm (false :: q).
      have Hl1 := length_lty_rfn_pshape l (take (px_len px (length x)) x) ζm (false :: q) Hsh.
      rewrite length_drop in HlA. rewrite length_take in Hl1.
      px_len_app Hl1 HlA x.
      destruct (take_drop_split (px_len px (length x)) _ _ _ Hl1 HlA) as [E1 E2].
      rewrite E1 E2 lty_rfn_pshape_join // (pctx_sstep_rshape K lt Hs) /= -HA.
      split; [exact Hr1|exact R2].
    - simpl in Hw |- *. destruct x as [|y xs]; simpl; [by intros ?? ?|].
      intros [|j] e; simpl; [|by rewrite take_0]. intros [= <-]. by apply IHK.
    - simpl in Hw |- *. destruct Hw as (Hs & Hw). intros _.
      destruct (pctx_rfn_slen K (array_to_list x) ζm (false :: q) r Hs Hw) as [HA HlA].
      have R := IHK lt r Hlsh (array_to_list x) (false :: q) Hw Hr. rewrite HA in R.
      rewrite parray_to_list_set //. rewrite HlA. apply length_parray_to_list.
    - cbn [pctx_rfn pctx_plug pctx_pat]. case_decide; [|by rewrite /prfn_dummy]. apply lty_rok_union.
      intros j lt' r' Hl Hr0. simpl in Hw. destruct (decide (j = i)) as [->|Hne].
      + rewrite hlookup_hlist_set in Hl. injection Hl as <-. rewrite pset_lookup in Hr0.
        injection Hr0 as <-. rewrite /pat_nth /= list_lookup_insert /=;
          [|rewrite /usib_pats length_hcmap; apply fin_to_nat_lt].
        by apply IHK.
      + rewrite hlookup_hlist_set_ne // in Hl.
        rewrite pset_lookup_ne // uentries_rfn_lookup Hl in Hr0.
        case_match; [|done]. injection Hr0 as <-.
        rewrite /pat_nth /= list_lookup_insert_ne; [|intros E; apply Hne; symmetry; by apply (inj fin_to_nat)].
        rewrite /usib_pats hcmap_lookup Hl /=. apply lty_rok_rfn.

    - simpl in Hw |- *. by apply IHK.
    - simpl in Hw |- *. rewrite length_arr_rfn. intros Hl. rewrite arr_rfn_len //.
      apply lty_rok_arr_join; [by apply pctx_rfn_lshape|by apply IHK].
    - simpl in Hw |- *. intros j e Hj. rewrite list_lookup_imap in Hj.
      apply fmap_Some in Hj as (y & _ & ->). case_decide; [by apply IHK|apply lty_rok_rfn].
  Qed.
End lty_rok.

(** * Unfolded unions: the cases of the node, and the facts on its chunks *)

(** The denotation of the entries of a folded union, at the bytes of its chunks. *)
Lemma popt_all_offset_intro {A} {F: A → Type} (P: ∀ X, nat → F X → Prop) {Xl: list A} offsets
    (xl: plist (λ X, option (F X)) Xl) :
  (∀ (j: fin (length Xl)) a, xl -!! j = Some a → P _ (nth (fin_to_nat j) offsets 0%nat) a) →
  popt_all_offset P offsets xl.
Proof.
  revert offsets. induction Xl as [|X Xl IH]; intros offsets; [done|]. destruct xl as [o xl]. intros H.
  split.
  - destruct o as [a|]; [|done]. have := H 0%fin a eq_refl. by destruct offsets.
  - apply IH. intros j a Ha. have := H (FS j) a Ha. simpl. by destruct offsets; [destruct (fin_to_nat j)|].
Qed.

Section union_cases.
  Context `{!typeG Σ}.

  (** The bytes of an unfolded union in its tree, from the pure facts of the node: the
      denotation at the tree is related to the bytes of the tree if the valid fields are, each
      at its own tree ([union_tpin]); outside the valid fields the bytes are those of the
      storage, which are plain and give the chunks ([union_frest]). *)
  Lemma ltype_obownb_maybe_moved {iv: bool} {col} bk o c v {𝔄} φ (ty: type 𝔄) m p r tπ d g tid l :
    ltype_obowncb col bk o c v iv (MaybeMoved φ ty) m p r tπ d g tid l ⊣⊢
      ∃ b, dflag_tok φ (1/2) b ∗
        ltype_obowncb col bk o c v iv (if b then OfTy ty else Moved ty) m p r tπ d g tid l.
  Proof.
    cbn [ltype_obowncb]. iSplit; iIntros "(%b & T & H)"; iExists b; iFrame "T"; by destruct b.
  Qed.

  Lemma big_sepL_pure_ok {A} (L: list A) (Φ: A → iProp Σ) (P: A → Prop) :
    (∀ a, a ∈ L → Φ a ⊢ ⌜P a⌝) → ([∗ list] a ∈ L, Φ a) ⊢ ⌜∀ a, a ∈ L → P a⌝.
  Proof.
    intros H. induction L as [|a L IH]; simpl; [iIntros "_ %b %Hb"; by apply not_elem_of_nil in Hb|].
    iIntros "[A L]". iDestruct (H a with "A") as %Ha; [by left|].
    iDestruct (IH with "L") as %HL; [intros b Hb; apply H; by right|].
    iPureIntro. intros b [->|Hb]%elem_of_cons; [done|by apply HL].
  Qed.

  Lemma upat_vm {𝔅l} {F G: syn_type → Type} (rs: plist (λ 𝔅, option (F 𝔅)) 𝔅l)
      (lts: hlist (λ 𝔅, option (G 𝔅)) 𝔅l) j :
    upat_p rs = hcmap (λ _ ol, bool_decide (is_Some ol)) lts →
    is_Some (rs -!! j) ↔ hcmap (λ _ ol, bool_decide (is_Some ol)) lts !! fin_to_nat j = Some true.
  Proof.
    intros Hpat. rewrite (proj1 (upat_p_eq _ _) Hpat j) hcmap_lookup.
    split; [intros Hs; by rewrite bool_decide_eq_true_2|intros [= Hb]; by apply bool_decide_eq_true_1 in Hb].
  Qed.

  Lemma union_node_pbrel {UL 𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) vm fbs
      (tπs: fin (length 𝔅l) → proph btree) tπ π :
    (∀ j, is_Some (rs -!! j) ↔ vm !! fin_to_nat j = Some true) →
    length fbs = union_size UL 𝔅l →
    union_tpin UL 𝔅l fbs vm tπs tπ → union_frest UL 𝔅l rc vm fbs → union_cpins UL rc rs tπ →
    (∀ j rj, rs -!! j = Some rj → pbrel (prfn_den rj π) (bt_bytes (tπs j π))) →
    pbrel (prfn_den (𝔄:=unionₛ UL 𝔅l) (inr (rc, rs)) π) (bt_bytes (tπ π)).
  Proof.
    intros Hv Hlen Htp [Hpl _] [Hcp _] Hc.
    destruct (Htp π) as (Hl & Hsl & Hfr).
    have Hslice : ∀ j rj, rs -!! j = Some rj →
        list_slice (union_offset UL 𝔅l j) (syn_bsize (𝔅l !!ₗ j)) (bt_bytes (tπ π)) = bt_bytes (tπs j π).
    { intros j rj Hj. exact (Hsl j (proj1 (Hv j) (mk_is_Some _ _ Hj))). }
    have Hfree : ∀ k, (∀ j: fin (length 𝔅l), is_Some (rs -!! j) →
        ¬ (union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat) → ufree UL 𝔅l vm k.
    { intros k H j Hj. apply H. by apply Hv. }
    cbn [prfn_den]. apply pbrel_union. split_and!.
    - by rewrite Hl Hlen syn_bsize_union.
    - intros k fb Hk Hnf.
      destruct (decide (Exists (λ j: fin (length 𝔅l), is_Some (rs -!! j) ∧
        (union_offset UL 𝔅l j ≤ k < union_offset UL 𝔅l j + syn_bsize (𝔅l !!ₗ j))%nat) (fin_enum (length 𝔅l))))
        as [(j & _ & [rj Hj] & Hjk)%Exists_exists|Hn]; last first.
      { have Hu : ufree UL 𝔅l vm k.
        { apply Hfree. intros j Hj Hjk. apply Hn, Exists_exists. exists j.
          split; [apply elem_of_fin_enum|done]. }
        apply (Hpl k fb); [by rewrite -Hfr|done]. }
      destruct (syn_nocell (𝔅l !!ₗ j)) eqn:Hnc.
      + have Hp := pbrel_nocell_plain _ _ (Is_true_eq_left _ Hnc) (Hc j rj Hj). apply Hp.
        rewrite -(Hslice j rj Hj). apply elem_of_list_lookup_2 with (k - union_offset UL 𝔅l j)%nat.
        rewrite lookup_list_slice decide_True; [|lia]. by rewrite -Hk; f_equal; lia.
      + exfalso. apply Hnf. eexists. split.
        * apply (ucfields_in _ _ _ j (prfn_den rj π)); [|done]. rewrite plookup_pmap Hj. done.
        * exact Hjk.
    - by rewrite Hcp.
    - apply uentries_intro. intros j y Hy. rewrite plookup_pmap /= in Hy.
      destruct (rs -!! j) as [rj|] eqn:Hj; [|done]. injection Hy as <-.
      change (nth (fin_to_nat j) (union_offsets UL 𝔅l) 0%nat) with (union_offset UL 𝔅l j).
      rewrite (Hslice j rj Hj). by apply Hc.
  Qed.

  (** The node of an unfolded union in byte-tree form, with the children [F]: its pure facts
      and its valid children, at the backend [γ :: bk] of its storage. *)
  Lemma union_cnode_cases UL {𝔅l} bk (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔅l)
      (F: ∀ 𝔅, lty 𝔅 → ucfun 𝔅) Xs p r tπ d g tid l :
    union_cnode UL bk (hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
      | Some lt => Some (F _ lt) | None => None end) lts) Xs p r tπ d g tid l ⊢
    ∃ rc rs γ fbs (tπs: fin (length 𝔅l) → proph btree), ⌜r = inr (rc, rs)⌝ ∗
      ⌜upat_p rs = hcmap (λ _ ol, bool_decide (is_Some ol)) lts ∧ length fbs = union_size UL 𝔅l ∧
        union_tpin UL 𝔅l fbs (hcmap (λ _ ol, bool_decide (is_Some ol)) lts) tπs tπ ∧
        union_frest UL 𝔅l rc (hcmap (λ _ ol, bool_decide (is_Some ol)) lts) fbs ∧
        union_cpins UL rc rs tπ ∧ union_tdep 𝔅l (hcmap (λ _ ol, bool_decide (is_Some ol)) lts) tπs tπ ∧
        union_msep UL rs⌝ ∗
      [∗ list] j ∈ fin_enum (length 𝔅l), match lts +!! j, rs -!! j with
        | Some lt, Some rj => F _ lt (γ :: bk) (pat_nth p j) rj (tπs j) d g tid (l +ₗ union_offset UL 𝔅l j)
        | _, _ => True end.
  Proof.
    iIntros "N". destruct r as [lr|[rc rs]]; [done|].
    have Hv : hcmap (λ _ oc, bool_decide (is_Some oc)) (hmap (G:=λ 𝔅, option (ucfun 𝔅))
        (λ _ ol, match ol with Some lt => Some (F _ lt) | None => None end) lts) =
      hcmap (λ _ ol, bool_decide (is_Some ol)) lts.
    { apply ucs_pat_ext=> j. rewrite hmap_hlookup. destruct (lts +!! j); split; by intros [].  }
    rewrite /union_cnode Hv.
    iDestruct "N" as (Hp _ γ fbs tπs (Hl & _ & Ht & Hf & Hc & Hd & Hm & _)) "(_ & _ & _ & C)".
    iExists rc, rs, γ, fbs, tπs. iSplit; [done|]. iSplit; [done|].
    iApply (big_sepL_mono with "C"). intros k j _. rewrite hmap_hlookup /uchild.
    destruct (lts +!! j); case_match; by iIntros "?".
  Qed.
End union_cases.

Section bown_obs.
  Context `{!typeG Σ}.

  Lemma bkfrz_sized {𝔄} bk (ty: type 𝔄) l x fbs : bkfrz bk ty l x fbs ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    rewrite bkfrz_b. iIntros "(_ & %R & %fv & _ & [%Hb [%HR _]] & _)". iPureIntro.
    destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|]. exfalso.
    apply (syn_fbytes_unsized R x fbs Hs (or_introl HR)). exact (proj1 (ty_fbytes_syn ty R x fbs) Hb).
  Qed.

  Lemma bkfrz_pbrel {𝔄} bk (ty: type 𝔄) l x fbs : bkfrz bk ty l x fbs -∗ ⌜∀ π, pbrel (vπ x π) fbs⌝.
  Proof.
    rewrite bkfrz_b. iIntros "(_ & %R & %fv & _ & [%Hb [%HR _]] & _)". iPureIntro. intros π.
    apply (pbrel_fbytes R); [done|]. exact (proj1 (ty_fbytes_syn ty R x fbs) Hb).
  Qed.

  Lemma bkfrz_length {𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs -∗ ⌜length fbs = syn_bsize 𝔄⌝.
  Proof. rewrite bkfrz_b. apply bytes_frz_b_length. Qed.

  Lemma bkfrz_slength {𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs ⊢ ⌜syn_sized 𝔄 ∧ length fbs = syn_bsize 𝔄⌝.
  Proof.
    iIntros "B". iDestruct (bkfrz_sized with "B") as %Hs. rewrite bkfrz_b.
    by iDestruct (bytes_frz_b_length with "B") as %Hl.
  Qed.

  Lemma struct_vpad_atb_ok bk L u 𝔅l pm l bs :
    struct_vpad_atb bk L u 𝔅l pm l bs ⊢ ⌜struct_vpad_ok L u 𝔅l pm l bs⌝.
  Proof.
    destruct bk; [apply struct_vpad_at_ok|]. rewrite /struct_vpad_atb /pad_own_atb /struct_vpad_ok.
    by destruct u; iIntros "[[% _] %]".
  Qed.

  Lemma ofty_rel_bb_obs {𝔄} bk m (ty: type 𝔄) x bπ d g tid l :
    ofty_rel_bb bk m ty (PlaceIn x) bπ d g tid l -∗ ⟨π, pbrel (vπ x π) (bπ π)⟩.
  Proof.
    iIntros "(%x' & %fbs & -> & %Hb & B & _)". iDestruct (bkfrz_pbrel with "B") as %Hp.
    iApply proph_obs_true=> π. by rewrite Hb.
  Qed.
  Lemma shr_blocked_owned_bb_obs {𝔄} bk m (ty: type 𝔄) α x bπ d g tid l :
    shr_blocked_owned_bb bk m ty α (PlaceIn x) bπ d g tid l -∗ ⟨π, pbrel (vπ x π) (bπ π)⟩.
  Proof.
    iIntros "(%x' & %fbs & -> & %Hb & [_ Hp] & _)". iApply (proph_obs_impl with "Hp")=> π. by rewrite Hb.
  Qed.

  (** A node at a position [UIn] (not fat) is sized: a leaf by its bytes (exact bytes of the
      static size, or shared bytes at a valid range of the static size) or by its blocked leaf
      ([uniq_blocked_owned_b] records it), the other nodes by their type. *)
  Local Lemma ltype_bown_uin_sized_node {iv: bool} {col o 𝔄} {bk} (lt: lty 𝔄) m p r bπ d g tid l :
    lty_bknode UIn lt → lty_openedb lt = false →
    ltype_obowncb col bk o false false iv lt m p r bπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    iIntros (Hu Ho) "H". destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
    have Hleaf0: ∀ (ty: type 𝔄) p r bπ, leaf_bownb bk false m ty p r bπ d g tid l -∗ False.
    { iIntros (ty p' r' bπ') "H". destruct r' as [lr|]; [|done].
      iAssert (∀ x fbs, bkfrz bk ty l x fbs -∗ False)%I as "Hb".
      { iIntros (x fbs) "B". by iDestruct (bkfrz_sized with "B") as %?. }
      destruct p'; rewrite /leaf_bownb;
        try (iDestruct "H" as (x fbs) "(_ & _ & B & _)"; by iApply "Hb").
      - by iDestruct "H" as "(_ & [_ %] & _)".
      - iDestruct "H" as (x fbs) "(_ & _ & _ & [%Hv _] & _)". rewrite ty_bsize_eq in Hv.
        by apply ptr_valid_range_sized in Hv. }
    have Hleaf: ∀ (ty: type 𝔄) p r tπ, bleaf (leaf_bownb bk false m ty p) r tπ d g tid l -∗ False.
    { iIntros (ty p' r' tπ') "(%bπ' & _ & H)". by iApply Hleaf0. }
    destruct lt; simpl in Hu; try done;
      (* A resolved leaf: by its frozen bytes. *)
      try (destruct r as [lr|]; [|done]; iDestruct "H" as (x fbs) "(_ & _ & B & _)";
        by iDestruct (bkfrz_sized with "B") as %?);
      try (destruct r as [lr|]; [|done]; by iDestruct "H" as (bs fbs) "(_ & _ & _ & _ & % & _)");
      try (destruct r as [lr|]; [|done]; by iDestruct "H" as (fbs) "(_ & _ & _ & _ & %)");
      try (exfalso; apply Hs; rewrite /syn_sized /=; done);
      try shrblk_ccase ltac:(fun Hn => by iApply (ltype_bown_shrblk_sized_nf with "H"));
      try (by iDestruct (Hleaf with "H") as "[]");
      subst; exfalso; apply Hs; by rewrite /syn_sized /=.
  Qed.

  (** (An opened node: its contents, at the same position.) *)
  Lemma ltype_bown_uin_sized {iv: bool} {col o 𝔄} {bk} (lt: lty 𝔄) m p r bπ d g tid l :
    lty_uniq_bor_ok UIn lt → ltype_obowncb col bk o false false iv lt m p r bπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    revert iv p r bπ. induction 𝔄, lt using lty_ind'; intros iv p r bπ Hb;
      try (iApply ltype_bown_uin_sized_node; [by apply lty_uniq_bor_ok_node|done]).
    iIntros "H". rewrite /= /opened_bnode. destruct p; try (by iDestruct "H" as "[]").
    iDestruct "H" as "[_ H]". iApply (IHlt with "H"). by destruct Hb.
  Qed.

  Lemma lty_uniq_bor_ok_rsshape {𝔄} (lt: lty 𝔄) : lty_uniq_bor_ok UESl lt → lty_rsshape lt.
  Proof.
    induction 𝔄, lt using lty_ind'; try (by intros [[] _]); try done.
    simpl. intros [_ [H1 H2]]. split; [by apply IHlt1|by apply IHlt2].
  Qed.

  Lemma leaf_bown_obs {𝔄} {bk} m (ty: type 𝔄) p r tπ d g tid l :
    leaf_rok p r → bleaf (leaf_bownb bk false m ty p) r tπ d g tid l -∗
    ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.
  Proof.
    iIntros (Hr) "(%bπ & %Ht & H)".
    iAssert ⟨π, pbrel (prfn_den r π) (bπ π)⟩%I with "[H]" as "O"; last first.
    { iApply (proph_obs_impl with "O"). intros π. by rewrite Ht. }
    destruct p; simpl in Hr;
      try (destruct Hr as [x ->]; rewrite prfn_den_in;
        first [by iApply (ofty_rel_bb_obs with "H")|by iApply (shr_blocked_owned_bb_obs with "H")]).
    all: destruct r as [lr|]; [|done]; rewrite prfn_den_inl;
      by iApply (uniq_blocked_owned_b_obs with "H").
  Qed.

  Lemma rleaf_bown_obs {𝔄} m (ty: type 𝔄) p r tπ d g tid l :
    leaf_rok p r → bleaf (rleaf_bown false m ty p) r tπ d g tid l -∗
    ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.
  Proof.
    iIntros (Hr) "(%bπ & %Ht & H)".
    iAssert ⟨π, pbrel (prfn_den r π) (bπ π)⟩%I with "[H]" as "O"; last first.
    { iApply (proph_obs_impl with "O"). intros π. by rewrite Ht. }
    destruct p; simpl in Hr;
      try (destruct Hr as [x ->]; rewrite prfn_den_in;
        first [by iApply (rofty_rel_b_obs with "H")|by iApply (rshr_blocked_owned_b_obs with "H")]).
    all: destruct r as [lr|]; [|done]; rewrite prfn_den_inl;
      by iApply (uniq_blocked_fat_owned_b_obs with "H").
  Qed.

  (** The observations of the elements of a slice node. *)
  Lemma big_sepL2_obs {A} m (Φ: nat → A → proph btree → iProp Σ)
      (Q: A → proph_asn → btree → Prop) (es: list A) tπs :
    (∀ j e tπ, es !! j = Some e → Φ j e tπ -∗ ▷^m ◇ ⟨π, Q e π (tπ π)⟩) →
    ([∗ list] j ↦ e; tπ ∈ es; tπs, Φ j e tπ) -∗
    ▷^m ◇ ⟨π, Forall2 (λ e t, Q e π t) es ((λ tπ, tπ π) <$> tπs)⟩.
  Proof.
    iInduction es as [|e es IH] forall (Φ tπs); iIntros (HΦ) "H".
    { iDestruct (big_sepL2_nil_inv_l with "H") as %->. iApply bi.laterN_intro. iModIntro.
      iApply proph_obs_true=> π. constructor. }
    iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs' ->) "[H1 H]".
    iDestruct (HΦ 0%nat e tπ with "H1") as "O1"; [done|].
    iDestruct ("IH" $! (λ j, Φ (S j)) with "[] H") as "O".
    { iPureIntro. intros j e' tπ' He'. by apply HΦ. }
    iNext. iMod "O1". iMod "O". iModIntro. iDestruct (proph_obs_and with "O1 O") as "O".
    iApply (proph_obs_impl with "O"). intros π [??]. by constructor.
  Qed.

  Lemma Forall2_pbrel_split {𝔅} (es: list (prfn 𝔅)) ts π :
    Forall2 (λ e t, pbrel (prfn_den e π) (bt_bytes t) ∧ length (bt_bytes t) = syn_bsize 𝔅)
      es ts →
    Forall2 pbrel ((λ e, prfn_den e π) <$> es) (bt_bytes <$> ts) ∧
    Forall (λ t, length (bt_bytes t) = syn_bsize 𝔅) ts ∧ length ts = length es.
  Proof.
    induction 1 as [|e t es ts [H1 H2] _ (IH1 & IH2 & IH3)]; [split_and!; by constructor|].
    split_and!; [by constructor|by constructor|simpl; lia].
  Qed.

  (** A slice whose byte state is the concatenation of those of its elements, from the
      observations of the elements. *)
  Lemma pbrel_slice_elems {𝔅} (es: list (prfn 𝔅)) (tπs: list (proph btree)) π :
    Forall2 (λ e t, pbrel (prfn_den e π) (bt_bytes t) ∧ length (bt_bytes t) = syn_bsize 𝔅)
      es ((λ tπ, tπ π) <$> tπs) →
    pbrel (prfn_den (𝔄:=sliceₛ 𝔅) (inr es) π) (bt_bytes (elems_tree tπs π)).
  Proof.
    intros HF. destruct (Forall2_pbrel_split _ _ _ HF) as (H1 & H2 & H3).
    rewrite /elems_tree /bt_concat. cbn [prfn_den bt_bytes].
    apply pbrel_slice_concat_len; [done|].
    by apply Forall_fmap.
  Qed.

  Lemma uk_field_uin k u b : k ≠ UNone → u && b = false → uk_field k u b = UIn.
  Proof. intros ? Hub. destruct k; try done; simpl; by rewrite Hub. Qed.

  Lemma uk_field_nnone k u b : k ≠ UNone → uk_field k u b ≠ UNone.
  Proof. destruct k; try done; simpl; by destruct (u && b). Qed.

  (** The non-tail fields of a struct node at a position below a unique borrow are sized. *)
  Lemma fields_bown_sized {iv: bool} {col o 𝔄l} {bk} k v u m (lts: hlist lty 𝔄l) offsets ps rs bπs d g tid l :
    k ≠ UNone → ltys_bok k u lts →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obowncb col bk o false (v && (u && b)) iv lt m) true lts)
      ps rs bπs d g tid l ⊢ ⌜Forall (λ 𝔄, Sized 𝔄) (if u then removelast 𝔄l else 𝔄l)⌝.
  Proof.
    intros Hk. revert offsets ps rs bπs.
    induction lts as [|𝔅 𝔅l lt lts IH]; intros offsets ps rs bπs Hus; [iIntros "_"; iPureIntro; destruct u; constructor|].
    destruct Hus as (Hu & Hus). iIntros "H".
    destruct offsets as [|o0 offsets]; [done|]. destruct bπs as [|bπ0 bπs]; [done|].
    destruct rs as [r0 rs]. iDestruct "H" as "[H0 H]".
    destruct lts as [|𝔅' 𝔅l' lt2 lts'].
    - destruct u; [iPureIntro; constructor|]. iEval (rewrite /= andb_false_r) in "H0".
      iDestruct (ltype_bown_uin_sized lt with "H0") as %Hs0.
      { rewrite -(uk_field_uin k false true) //. }
      iPureIntro. by constructor.
    - iEval (rewrite /= !andb_false_r) in "H0".
      iDestruct (ltype_bown_uin_sized lt with "H0") as %Hs0.
      { rewrite -(uk_field_uin k u false) //; by rewrite andb_false_r. }
      iDestruct (IH offsets (tail ps) rs bπs Hus with "H") as %Hrest.
      iPureIntro. destruct u; by constructor.
  Qed.


  Lemma lty_bknode_utail {𝔄} (lt: lty 𝔄) : lty_bknode UTail lt → lty_esized lt.
  Proof. destruct lt; simpl; try done; by intros [? ?]. Qed.

  Lemma lty_esized_vlen {𝔄} (lt: lty 𝔄) : lty_esized lt → pbrel_vlen_ok 𝔄.
  Proof. rewrite /lty_esized. destruct 𝔄; try done. apply pbrel_vlen_ok_slice. Qed.

  Lemma ltys_last_vlen {𝔄l} (lts: hlist lty 𝔄l) :
    ltys_bok URoot true lts → ∀ 𝔗, last 𝔄l = Some 𝔗 → pbrel_vlen_ok 𝔗.
  Proof.
    induction lts as [|𝔅 𝔅l lt lts IH]; [done|]. intros (Hu & Hus) 𝔗.
    destruct lts as [|𝔅' 𝔅l' lt' lts'].
    - simpl. intros [= <-]. apply (lty_esized_vlen lt), lty_bknode_utail, lty_uniq_bor_ok_node, Hu.
    - rewrite last_cons_cons. by apply IH.
  Qed.

  (** The metadata observation of a pointee in [Uniq] mode: stored in [cpd_own] (also that of
      [uniq_blocked_uniq]), pure at an unblocked leaf at its current value. *)
  Lemma cpd_own_mobs {𝔄} κ ξi (ty: type 𝔄) p node r d g tid l :
    cpd_own κ ξi ty p node r d g tid l -∗ prfn_mobs r.
  Proof. iIntros "(%x₀ & %κp & %γ & %γf & %idx & %ζl & _ & _ & _ & $ & _)". Qed.

  Lemma leaf_uniq_mobs {𝔄} κ ξi (ty: type 𝔄) p r d g tid l :
    leaf_rok p r → leaf_uniq false κ ξi ty p r d g tid l -∗ prfn_mobs r.
  Proof.
    iIntros (Hr) "H". destruct p; simpl in Hr;
      try (destruct Hr as [x ->]; iApply prfn_mobs_in).
    all: destruct r as [lr|]; [|done]; rewrite /= /uniq_blocked_uniq; destruct lr as [|x0 f fb];
      try (by iDestruct "H" as "[]"); try (by iDestruct "H" as "[[] _]");
      by iApply (cpd_own_mobs with "H").
  Qed.

  Lemma ltype_own_uniq_mobs {o 𝔄} (lt: lty 𝔄) v κ ξi p r d g tid l :
    lty_rok lt p r →
    ltype_own_ogcp o false v false lt (Uniq κ ξi) p r d g tid l -∗ ◇ prfn_mobs r.
  Proof.
    iIntros (Hr) "H". iModIntro.
    destruct lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ'|𝔅 n lt'|𝔅l L u lts|𝔅 ltc α|𝔅l EL tyl i lt'|𝔅 lt' κ'|𝔅 ty|
      𝔅 lt' κ'|𝔅 ty|𝔅 ty|𝔅 n lt'|𝔅 lt1 lt2 px|𝔅 n ? ty lt'|𝔅l UL tyl ub ults|𝔄o lto tyo κo κlo| |Aa ka Hka tya wa lta|𝔅s ELs ltss| |];
      simpl in Hr; try shrblk_icase "H"; simpl in Hr;
      try (destruct ub; [by iDestruct "H" as "[]"|]);
      try (iApply (leaf_uniq_mobs with "[H]"); [done|by destruct v]);
      try (iDestruct "H" as "[H _]"; by iApply (cpd_own_mobs with "H"));
      try (iDestruct "H" as "[_ [H _]]"; by iApply (cpd_own_mobs with "H")); try done.
    - simpl. destruct u; [iDestruct "H" as "[_ [H _]]"|iDestruct "H" as "[H _]"];
        by iApply (cpd_own_mobs with "H").
    - iDestruct "H" as "[H _]". by iApply (leaf_uniq_mobs with "H").
  Qed.

  (** The same in [Owned] mode at a fat position (the pointee of an owned pointer). *)
  Lemma rleaf_owned_s_mobs {𝔄} m (ty: type 𝔄) p r d g tid l :
    leaf_rok p r → rleaf_owned_s false m ty p r d g tid l -∗ prfn_mobs r.
  Proof.
    iIntros (Hr) "H". destruct p; simpl in Hr;
      try (destruct Hr as [x ->]; iApply prfn_mobs_in).
    all: destruct r as [lr|]; [|done]; rewrite prfn_mobs_inl;
      by iDestruct "H" as (bπ) "(_ & _ & _ & _ & $ & _)".
  Qed.

  Lemma prfn_mobs_slice {𝔅} (es: list (prfn 𝔅)) : ⊢ prfn_mobs (𝔄:=sliceₛ 𝔅) (inr es).
  Proof. iApply proph_obs_true=> π. by rewrite prfn_pmeta_slice /= length_fmap. Qed.

  (** A shared-blocked compound place is sized, or at a fat position, where its node keeps the
      metadata observation ([prfn_fmeta]). *)
  Lemma ltype_own_shrblk_mobs {iv: bool} {col o} v {𝔄} (lt: lty 𝔄) α m p r d g tid l :
    lty_ofty lt = false →
    ltype_own_cogcp col o false v iv (ShrBlocked lt α) (Owned m) p r d g tid l ⊢ prfn_mobs r.
  Proof.
    intros Hn. rewrite ltype_own_bown. iIntros "[%tπ H]".
    iDestruct (ltype_bown_shrblk_facts with "H") as "[[%Hs [_ %Hf]] _]"; [done|].
    destruct Hs as [Hs|Hs]; [by iApply prfn_mobs_sized|]. iApply proph_obs_true=> π. by apply Hf.
  Qed.

  Lemma fields_fat_mobs {iv: bool} {col o 𝔄l} (lts: hlist lty 𝔄l) m offsets ps rs d g tid l :
    HForall (λ 𝔅 lt, ∀ m p r d g tid l, lty_rok lt p r →
      ltype_own_cogcp col o false true iv lt (Owned m) p r d g tid l -∗ ◇ prfn_mobs r) lts →
    ltys_rok lts ps rs →
    fields_node offsets (hmap_lastb (λ _ b lt, ltype_own_cogcp col o false b iv lt (Owned m)) true lts) ps rs
      d g tid l -∗
    ◇ ⟨π, last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0)
      (pmap (λ _ r', prfn_den r' π) rs))) = last (prfns_pmeta rs)⟩.
  Proof.
    intros IH. revert offsets ps rs.
    induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros offsets ps rs Hr.
    { iIntros "_ !>". by iApply proph_obs_true. }
    destruct offsets as [|o0 offsets]; [by iIntros "[]"|]. destruct rs as [r0 rs].
    destruct Hr as [Hr0 Hr]. destruct lts as [|lt2 lts'].
    - iIntros "[H _]". iMod (Hlt _ _ _ _ _ _ _ Hr0 with "H") as "O". iModIntro.
      destruct rs. iApply (proph_obs_impl with "O"). intros π. by rewrite /prfns_pmeta /= => ->.
    - iIntros "[_ H]". iMod (IH' with "H") as "O"; [exact Hr|]. iModIntro.
      destruct rs as [r1 rs]. iApply (proph_obs_impl with "O"). intros π. done.
  Qed.

  Lemma ltype_own_fat_mobs {iv: bool} {col o 𝔄} (lt: lty 𝔄) m p r d g tid l :
    lty_rok lt p r →
    ltype_own_cogcp col o false true iv lt (Owned m) p r d g tid l -∗ ◇ prfn_mobs r.
  Proof.
    revert iv m p r d g tid l.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 ty α|𝔅l EL tyl i lt' _|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 ty|𝔅 n lt' _|𝔅 lt1 lt2 px _ _|𝔅 n ? ty lt' _|𝔅l UL tyl i lt' _|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros iv m p r d g tid l Hr; iIntros "H"; simpl in Hr;
      try shrblk_ccase ltac:(fun Hn => iModIntro; by iApply (ltype_own_shrblk_mobs with "H"));
      simpl in Hr;
      try (iModIntro; by iApply (rleaf_owned_s_mobs with "H"));
      try (iModIntro; by iApply prfn_mobs_sized);
      try (destruct Hr as [x ->]; iModIntro; by iApply prfn_mobs_in);
      try (destruct r as [lr|es]; [by iDestruct "H" as "[]"|]; iModIntro; by iApply prfn_mobs_slice).
    2: { rewrite /opened_node. destruct p; try done. iDestruct "H" as "[_ H]".
      by iApply (IHo with "H"). }
    destruct u; [|iModIntro; by iApply prfn_mobs_sized].
    destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
    iAssert (fields_node (struct_goffsets L true 𝔄l (prfn_pmeta (inr rs)))
      (hmap_lastb (λ _ b lt, ltype_own_cogcp col o false b iv lt (Owned m)) true lts) (pat_struct p) rs
      d g tid l) with "[H]" as "H"; [by iDestruct "H" as "[$ _]"|].
    apply (lty_rok_struct _ _) in Hr.
    iMod (fields_fat_mobs with "H") as "O"; [exact (HForall_impl _ _ _ (λ _ _ H, H iv) IH)|exact Hr|].
    iModIntro. rewrite /prfn_mobs prfn_pmeta_gstruct. iApply (proph_obs_impl with "O").
    intros π. simpl. by intros ->.
  Qed.

  (** The byte observation of a node, given the metadata observation of its root (below
      [m] owned pointers, the pointees of the unique borrows are below [m] laters). *)
  Definition bown_obs_stmt (o: bool) {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ col bk k v iv m p r bπ d g tid l, k ≠ UNone → lty_uniq_bor_ok k lt → lty_rok lt p r →
      ⊢ prfn_mobs r -∗ ltype_obowncb col bk o false v iv lt m p r bπ d g tid l -∗
        ▷^m ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩.

  Lemma fields_bown_obs {iv: bool} {o 𝔄l} {col bk} k v u m (lts: hlist lty 𝔄l) offsets ps rs bπs d g tid l :
    HForall (λ _ lt, bown_obs_stmt o lt) lts →
    k ≠ UNone → ltys_bok k u lts → ltys_rok lts ps rs →
    ⊢ (⌜u = true⌝ -∗ ⟨π, default PMThin (last (plist_to_list (pmap (λ 𝔅 x0, @sem_pmeta 𝔅 x0)
        (pmap (λ _ r', prfn_den r' π) rs)))) = default PMThin (last (prfns_pmeta rs))⟩) -∗
      fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obowncb col bk o false (v && (u && b)) iv lt m) true lts)
        ps rs bπs d g tid l -∗
      ▷^m ◇ ⟨π, pbrels (pmap (G:=proph_interp_of_syn_type) (λ 𝔅 (r: prfn 𝔅), prfn_den r π) rs)
        ((λ bπ, bt_bytes (bπ π)) <$> bπs)⟩.
  Proof.
    intros IH Hk. revert offsets ps rs bπs.
    induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros offsets ps rs bπs Hu Hr.
    { iIntros "_ %Hb'". subst. iApply bi.laterN_intro. iModIntro. by iApply proph_obs_true. }
    destruct offsets as [|o0 offsets]; [by iIntros "_ []"|]. destruct bπs as [|bπ0 bπs]; [by iIntros "_ []"|].
    destruct rs as [r0 rs]. destruct Hu as (Hu0 & Hus). destruct Hr as [Hr0 Hrs].
    iIntros "C [H0 H]".
    destruct lts as [|𝔅' 𝔅l' lt2 lts'].
    - destruct u.
      + iAssert (prfn_mobs r0) with "[C]" as "#M0".
        { iDestruct ("C" with "[//]") as "M". iApply (proph_obs_impl with "M"). by intros π. }
        iDestruct (Hlt col bk (uk_field k true true) (v && (true && true)) _ m _ r0 bπ0 d g tid (l +ₗ o0)
          with "M0 H0") as "O"; [by apply uk_field_nnone|done|done|].
        iDestruct "H" as %->. iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O").
        intros π ?. by split.
      + iEval (rewrite /= andb_false_r) in "H0".
        have Hui : lty_uniq_bor_ok UIn lt.
        { rewrite -(uk_field_uin k false true) //. }
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lt _ _ _ _ _ _ _ _ Hui)
          with "H0") as "[H0 %Hs0]".
        iDestruct (Hlt col bk (uk_field k false true) false _ m _ r0 bπ0 d g tid (l +ₗ o0)
          with "[] H0") as "O"; [by apply uk_field_nnone|done|done|by iApply prfn_mobs_sized|].
        iDestruct "H" as %->. iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O").
        intros π ?. by split.
    - iEval (rewrite /= !andb_false_r) in "H0".
      have Hui : lty_uniq_bor_ok UIn lt.
      { rewrite -(uk_field_uin k u false) //; by rewrite andb_false_r. }
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lt _ _ _ _ _ _ _ _ Hui)
        with "H0") as "[H0 %Hs0]".
      iDestruct (Hlt col bk (uk_field k u false) false _ m _ r0 bπ0 d g tid (l +ₗ o0)
        with "[] H0") as "O"; [by apply uk_field_nnone|done|done|by iApply prfn_mobs_sized|].
      iDestruct (IH' offsets (tail ps) rs bπs with "[C] H") as "O'"; [done|done| |].
      { iIntros (Hu1). iDestruct ("C" with "[//]") as "M". iApply (proph_obs_impl with "M").
        destruct rs as [r1 rs1]. intros π H. exact H. }
      iNext. iMod "O". iMod "O'". iModIntro. iDestruct (proph_obs_and with "O O'") as "O".
      iApply (proph_obs_impl with "O"). intros π [??]. by split.
  Qed.

  Lemma big_sepL_laterN_obs {A} m (L: list A) (Φ: A → iProp Σ) (P: A → proph_asn → Prop) :
    (∀ a, a ∈ L → Φ a -∗ ▷^m ◇ ⟨π, P a π⟩) →
    ([∗ list] a ∈ L, Φ a) -∗ ▷^m ◇ ⟨π, ∀ a, a ∈ L → P a π⟩.
  Proof.
    intros H. induction L as [|a L IH]; simpl.
    { iIntros "_". iApply bi.laterN_intro. iModIntro. iApply proph_obs_true=> π a Ha.
      by apply not_elem_of_nil in Ha. }
    iIntros "[A L]". iDestruct (H a with "A") as "Oa"; [by left|].
    iDestruct (IH with "L") as "OL"; [intros b Hb; apply H; by right|].
    iNext. iMod "Oa". iMod "OL". iModIntro. iDestruct (proph_obs_and with "Oa OL") as "O".
    iApply (proph_obs_impl with "O"). intros π [Ha HL] b [->|Hb]%elem_of_cons; [done|by apply HL].
  Qed.

  Lemma ltype_bown_obs_gen o {𝔄} (lt: lty 𝔄) : bown_obs_stmt o lt.
  Proof.
    revert o.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 ty α|𝔅l EL tyl i lt' IH|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte IHe|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros o col bk k v iv m p r bπ d g tid l Hk Hu Hr; iIntros "#Mo H"; simpl in Hr;
      try specialize (IH o); try specialize (IH1 o); try specialize (IH2 o);
      try specialize (IHo o); try specialize (IHa o);
      try (have {}IH := HForall_impl _ _ _ (λ _ _ H, H o) IH);
      try shrblk_ccase ltac:(fun Hn => iApply bi.laterN_intro; iModIntro;
        by iDestruct (ltype_bown_shrblk_facts with "H") as "(_ & _ & _ & $)"); simpl in Hr;
      try (iApply bi.laterN_intro; iModIntro; destruct v;
        [by iApply (rleaf_bown_obs with "H")|by iApply (leaf_bown_obs with "H")]);
      try (exfalso; destruct k; by destruct Hu as [[] _]).
    - (* UniqLty *)
      destruct r as [lr|[[l' r'] ξi]];
        [by destruct col; first [iDestruct "H" as "[[]|[]]"|iDestruct "H" as "[]"]|].
      iAssert (ptr_bcellb bk l l' (prfn_pmeta r') bπ ∗ ▷^m ◇ prfn_mobs r')%I with "[H]" as "[B M]".
      { destruct col; [iDestruct "H" as "[H|H]"|].
        2: { rewrite /uniq_col_bnodeb. iDestruct "H" as "([%y ->] & %tπ' & $ & _)".
          iApply bi.laterN_intro. iModIntro. iApply prfn_mobs_in. }
        all: iDestruct "H" as (tπ') "($ & _ & _ & _ & _ & _ & C)"; iNext;
          iDestruct "C" as "(_ & %d' & %g' & _ & C)";
          (iApply (ltype_own_uniq_mobs with "[C]"); [done|iApply ltype_uown_t_ex; by iExists tπ']). }
      iDestruct "B" as (bs Hbs) "B".
      rewrite ptr_vcell_atb_eq. iDestruct "B" as "(_ & %Hpv & _)".
      iNext. iMod "M" as "M". iModIntro. iApply (proph_obs_impl with "M"). intros π Hm.
      rewrite Hbs. apply (pbrel_uniq_bor_ptr _ l'). simpl. by rewrite Hm.
    - (* OwnPtrLty *)
      destruct r as [lr|[[l' bs0] r']]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπ') "(B & _ & _ & _ & _ & _ & _ & C)". iDestruct "B" as (bs Hbs) "B".
      rewrite ptr_vcell_atb_eq. iDestruct "B" as "(_ & %Hpv & _)".
      iDestruct (ltype_bown_own with "C") as "C".
      iApply bi.laterN_intro. iMod (ltype_own_fat_mobs with "C") as "M"; [done|]. iModIntro.
      iApply (proph_obs_impl with "M"). intros π Hm.
      rewrite Hbs. apply pbrel_box_ptr. simpl. by rewrite ?Hm.
    - (* GStructLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (bπs bs Hbπ) "[F P]".
      apply lty_uniq_bor_ok_struct in Hu as [Hn Hus].
      apply (lty_rok_struct _ _) in Hr.
      iDestruct (bi.persistent_entails_r _ _ (fields_bown_sized k v u m lts _ _ _ _ _ _ _ _ Hk Hus)
        with "F") as "[F %Hsz]".
      have Ht : u → ∀ 𝔗, last 𝔄l = Some 𝔗 → pbrel_vlen_ok 𝔗.
      { intros Hu1. destruct u; [|done]. have Hk' : k = URoot by destruct k.
        subst k. by apply (ltys_last_vlen lts). }
      iAssert ⌜length bs = (if u then mty_size (lm_vmty (syn_meta (gstructₛ L u 𝔄l))
        (prfn_pmeta (𝔄:=gstructₛ L u 𝔄l) (inr rs))) else struct_size L 𝔄l)⌝%I as %Hbs.
      { iDestruct (struct_vpad_atb_ok with "P") as %[? _]. by destruct u. }
      iDestruct (fields_bown_obs with "[] F") as "O"; [done|done|done|done| |].
      { iIntros (->). iApply (proph_obs_impl with "Mo"). intros π.
        rewrite prfn_pmeta_gstruct. done. }
      iNext. iMod "O". iModIntro. iDestruct (proph_obs_and with "O Mo") as "O".
      iApply (proph_obs_impl with "O"). intros π [HF Hm]. rewrite Hbπ /struct_tree.
      have HF' : pbrels (pmap (G:=proph_interp_of_syn_type) (λ X (r: prfn X), prfn_den r π) rs)
        (bt_bytes <$> ((λ tπ, tπ π) <$> bπs)).
      { rewrite -list_fmap_compose. exact HF. }
      change (bt_bytes (bt_fill ?o ?ts ?b)) with (fill_fields (zip o (bt_bytes <$> ts)) b).
      destruct u.
      + apply (pbrel_tstruct_fill_den _ _ _ _ _ _ (prfn_pmeta (𝔄:=tstructₛ L 𝔄l) (inr rs)));
          [done|by apply Ht| |exact Hbs|exact HF'].
        first [exact Hm|exact (eq_sym Hm)|by rewrite Hm|by rewrite -Hm].
      + by apply pbrel_gstruct_fill_sized.
    - (* SumLty *)
      destruct r as [lr|s]; [by iDestruct "H" as "[]"|].
      iEval (cbn [ltype_obowncb]; rewrite /sum_bnodeb) in "H".
      destruct (psum_proj i s) as [r'|] eqn:Hs; last first.
      { iDestruct "H" as "[]". }
      iDestruct "H" as (b1 b2 bπ' Hbπ) "[R C]". rewrite enum_rest_atb_eq.
      iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      have Hui : lty_uniq_bor_ok UIn lt' by rewrite -Hk'.
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lt' _ _ _ _ _ _ _ _ Hui)
        with "C") as "[C %Hsz]".
      iDestruct (IH col bk (uk_in k) false _ m _ r' bπ' with "[] C") as "O";
        [by rewrite Hk'|done|done|by iApply prfn_mobs_sized|].
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hy.
      have ?: Sized (𝔅l !!ₗ i) := Hsz. have Hly := pbrel_length _ _ Hy.
      rewrite Hbπ (psum_proj_Some _ _ _ Hs).
      change (inr (pinj i r')) with (prfn_sum (EL:=EL) i r').
      rewrite prfn_den_sum /=. by apply pbrel_enum_fill.
    - (* ShrLty *)
      iDestruct "H" as "[H _]". iApply bi.laterN_intro. iModIntro.
      by iApply (leaf_bown_obs with "H").
    - (* OfRes: the frozen bytes of its value *)
      destruct Hr as [x ->]. iDestruct "H" as (x' fbs) "(%Hx & %Hb & B & _)". subst x'.
      iDestruct (bkfrz_pbrel with "B") as %Hp.
      iApply bi.laterN_intro. iModIntro. iApply proph_obs_true=> π. rewrite prfn_den_in Hb. apply Hp.
    - (* ResUniqLty: its pointer bytes (to a sized referent) *)
      destruct r as [lr|[[l' r'] ξi]]; [by iDestruct "H" as "[]"|].
      destruct Hu as [Hu _]. have Hz : syn_sized 𝔅 by destruct k.
      iDestruct "H" as "(B & _)". iDestruct "B" as (bs Hbs) "B".
      rewrite ptr_vcell_atb_eq. iDestruct "B" as "(_ & %Hpv & _)".
      iDestruct (prfn_mobs_sized r' Hz) as "M".
      iApply bi.laterN_intro. iModIntro. iApply (proph_obs_impl with "M"). intros π Hm.
      rewrite Hbs. apply (pbrel_uniq_bor_ptr _ l'). simpl. by rewrite Hm.
    - (* Moved: the byte witness *)
      destruct Hr as [x ->]. iDestruct "H" as (bs fbs Hb Hw) "_".
      iApply bi.laterN_intro. iModIntro. iApply proph_obs_true=> π. rewrite prfn_den_in Hb. apply Hw.
    - (* SliceLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (bπs Hbπ) "E". destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_obs m _ (λ e π t,
        pbrel (prfn_den e π) (bt_bytes t) ∧ length (bt_bytes t) = syn_bsize 𝔅) with "E") as "O".
      { intros j e bπ' Hj. iIntros "L".
        have Hui : lty_uniq_bor_ok UIn lte by rewrite -Hk'.
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lte _ _ _ _ _ _ _ _ Hui)
          with "L") as "[L %Hsz]".
        have ?: Sized 𝔅 := Hsz.
        iDestruct (IHe true _ bk (uk_in k) false _ m _ e bπ' with "[] L") as "O";
          [by rewrite Hk'|done|by eapply Hr|by iApply prfn_mobs_sized|].
        iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hp.
        split; [exact Hp|]. by eapply pbrel_length. }
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π HF.
      rewrite Hbπ. by apply pbrel_slice_elems.
    - (* ArrayLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hlen bπs Hbπ) "E". destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_obs m _ (λ e π t,
        pbrel (prfn_den e π) (bt_bytes t) ∧ length (bt_bytes t) = syn_bsize 𝔅) with "E") as "O".
      { intros j e bπ' Hj. iIntros "L".
        have Hui : lty_uniq_bor_ok UIn lt' by rewrite -Hk'.
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lt' _ _ _ _ _ _ _ _ Hui)
          with "L") as "[L %Hsz]".
        have ?: Sized 𝔅 := Hsz.
        iDestruct (IH col bk (uk_in k) false _ m _ e bπ' with "[] L") as "O";
          [by rewrite Hk'|done| |by iApply prfn_mobs_sized|].
        { apply Hr. rewrite take_ge //. lia. }
        iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hp.
        split; [exact Hp|]. by eapply pbrel_length. }
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π HF.
      rewrite Hbπ. by apply pbrel_slice_elems.
    - (* ConcatLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hpx bπ1 bπ2 Hbπ) "[C1 C2]". destruct Hu as [_ [Hu1 Hu2]].
      have Hk' : uk_slice k = UESl by destruct k.
      rewrite Hk' in Hu1 Hu2.
      have Hq1 := lty_uniq_bor_ok_rsshape _ Hu1. have Hq2 := lty_uniq_bor_ok_rsshape _ Hu2.
      destruct (Hr (lty_rsshape_rpshape _ Hq1) (lty_rsshape_rpshape _ Hq2)) as [Hr1 Hr2].
      rewrite (lty_rsshape_rshape _ Hq1) /= in Hr1. rewrite (lty_rsshape_rshape _ Hq2) /= in Hr2.
      iEval (rewrite (lty_rsshape_rshape _ Hq1) /=) in "C1".
      iEval (rewrite (lty_rsshape_rshape _ Hq2) /=) in "C2".
      iDestruct (IH1 col bk UESl true _ m _ _ bπ1 with "[] C1") as "O1";
        [done|done|done|iApply prfn_mobs_slice|].
      iDestruct (IH2 col bk UESl true _ m _ _ bπ2 with "[] C2") as "O2";
        [done|done|done|iApply prfn_mobs_slice|].
      iNext. iMod "O1". iMod "O2". iModIntro. iDestruct (proph_obs_and with "O1 O2") as "O".
      iApply (proph_obs_impl with "O"). intros π [H1 H2].
      rewrite Hbπ -(take_drop (px_len px (length es)) es). cbn [prfn_den]. rewrite fmap_app.
      by apply pbrel_slice_app.
    - (* AsSliceLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[C _]". destruct Hu as [Hn Hu'].
      have Hsz : syn_sized 𝔅 by destruct k; try done; destruct Hn.
      have Hk' : uk_slice k = UESl by destruct k.
      rewrite Hk' in Hu'.
      iDestruct (IH col bk UESl false _ m _ _ bπ with "[] C") as "O";
        [done|done|by apply Hr, lty_uniq_bor_ok_rsshape|iApply prfn_mobs_slice|].
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hp.
      have ?: Sized 𝔅 := Hsz. apply pbrel_array_of_slice.
      rewrite -(prfn_den_arr_split (inr rs)). exact Hp.
    - (* UnionLty: the valid fields at their byte states, the rest from the storage *)
      iEval (cbn [ltype_obowncb]) in "H".
      iDestruct (union_cnode_cases _ _ _ (λ 𝔅 lt bk', ltype_obowncb col bk' o false false false lt m) with "H")
        as (rc rs γ fbs tπs ->) "[%Hf C]".
      destruct Hf as (Hpat & Hlen & Htp & Hfr & Hcp & _).
      destruct Hu as [_ Hu']. have Hk' : uk_in k = UIn by destruct k.
      iAssert (▷^m ◇ ⟨π, ∀ j, j ∈ fin_enum (length 𝔅l) → ∀ rj, rs -!! j = Some rj →
        pbrel (prfn_den rj π) (bt_bytes (tπs j π))⟩)%I with "[C]" as "O".
      { iApply (big_sepL_laterN_obs with "C"). intros j _. cbn beta.
        destruct (ults +!! j) as [lt|] eqn:Ej; last first.
        { iIntros "_". iApply bi.laterN_intro. iModIntro. iApply proph_obs_true=> π rj Hj.
          exfalso. have := proj1 (proj1 (upat_p_eq _ _) Hpat j) (mk_is_Some _ _ Hj).
          rewrite Ej. by intros [? ?]. }
        destruct (rs -!! j) as [rj|] eqn:Hj; last first.
        { iIntros "_". iApply bi.laterN_intro. iModIntro. by iApply proph_obs_true=> π ?. }
        iIntros "Cj".
        have Hui : lty_uniq_bor_ok UIn lt.
        { revert Hu'. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hs.
          have := Hs j. by rewrite Ej Hk'. }
        have Hrj := proj1 (lty_rok_union UL tyl ults p rc rs) Hr j lt rj Ej Hj.
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized lt _ _ _ _ _ _ _ _ Hui)
          with "Cj") as "[Cj %Hsz]".
        iDestruct (HForall_hlookup _ _ j IH lt Ej o col (γ :: bk) UIn false _ m _ rj (tπs j) with "[] Cj")
          as "O"; [done|done|done|by iApply prfn_mobs_sized|].
        iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). by intros π ? ? [= <-]. }
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hc.
      apply (union_node_pbrel rc rs (hcmap (λ _ ol, bool_decide (is_Some ol)) ults) fbs tπs);
        [|done|done|done|done|].
      { intros j. by apply upat_vm. }
      intros j rj Hj. apply (Hc j); [apply elem_of_fin_enum|done].
    - (* OpenedLty: transparent *)
      rewrite /opened_bnode. destruct p; try done. iDestruct "H" as "[_ H]".
      iApply (IHo col bk k v _ m with "Mo H"); [done|by destruct Hu|done].
    - (* DropBlocked: the byte witness *)
      destruct Hr as [x ->]. iDestruct "H" as (fbs Hb Hw) "_".
      iApply bi.laterN_intro. iModIntro. iApply proph_obs_true=> π. rewrite prfn_den_in Hb. apply Hw.
    - (* AsArrayLty: the array *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as ([Hk0 Hes]) "C". destruct Hu as [Hn Hu'].
      destruct k; simpl in Hn; try done;
        (have Hl : length es = ka by rewrite -Hes length_arr_split);
        (iDestruct (IHa col bk UIn false _ m _ _ bπ with "[] C") as "O";
          [done|done|by apply Hr|by iApply prfn_mobs_sized|]);
        iNext; iMod "O"; iModIntro; iApply (proph_obs_impl with "O"); intros π Hp;
        rewrite -Hes prfn_den_arr_split; by apply pbrel_slice_of_array.
    - (* SumAnyLty: the sum place at the variant of the refinement *)
      iRevert "H". sumany_case r j r' IHs IHj. iIntros "H".
      iDestruct "H" as (b1 b2 bπ' Hbπ) "(R & _ & C)". rewrite enum_rest_atb_eq.
      iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hu as [_ Hu']. revert Hu'. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hu'.
      have Hk' : uk_in k = UIn by destruct k.
      have Hui : lty_uniq_bor_ok UIn (ltss +!! j) by rewrite -Hk'; apply Hu'.
      have Hrj : lty_rok (ltss +!! j) (pat_nth (pat_sum p) j) r'.
      { revert Hr. rewrite /prfn_sum /= to_xsum_pinj hmap_hlookup. done. }
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized (ltss +!! j) _ _ _ _ _ _ _ _ Hui)
        with "C") as "[C %Hsz]".
      iDestruct (IHj o col bk (uk_in k) false _ m _ r' bπ' with "[] C") as "O";
        [by rewrite Hk'|done|done|by iApply prfn_mobs_sized|].
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hy.
      have ?: Sized (𝔄s !!ₗ j) := Hsz. have Hly := pbrel_length _ _ Hy.
      rewrite Hbπ prfn_den_sum /=. by apply pbrel_enum_fill.
    - (* SliceAtLty: the focused element at [o], the others at [true] *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[_ (%bπs & %Hbπ & E)]". destruct Hu as [_ [HuS HuX]].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_obs m _ (λ e π t,
        pbrel (prfn_den e π) (bt_bytes t) ∧ length (bt_bytes t) = syn_bsize 𝔄) with "E") as "O".
      { intros j e bπ' Hj. iIntros "L". have Hrj := Hr j e Hj. revert Hrj.
        destruct (decide _); intros Hrj.
        - have Hui : lty_uniq_bor_ok UIn ltX by rewrite -Hk'.
          iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized ltX _ _ _ _ _ _ _ _ Hui)
            with "L") as "[L %Hsz]".
          have ?: Sized 𝔄 := Hsz.
          iDestruct (IHX o col bk (uk_in k) false _ m _ e bπ' with "[] L") as "O";
            [by rewrite Hk'|done|done|by iApply prfn_mobs_sized|].
          iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hp.
          split; [exact Hp|]. by eapply pbrel_length.
        - have Hui : lty_uniq_bor_ok UIn ltS by rewrite -Hk'.
          iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized ltS _ _ _ _ _ _ _ _ Hui)
            with "L") as "[L %Hsz]".
          have ?: Sized 𝔄 := Hsz.
          iDestruct (IHS true _ bk (uk_in k) false _ m _ e bπ' with "[] L") as "O";
            [by rewrite Hk'|done|done|by iApply prfn_mobs_sized|].
          iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π Hp.
          split; [exact Hp|]. by eapply pbrel_length. }
      iNext. iMod "O". iModIntro. iApply (proph_obs_impl with "O"). intros π HF.
      rewrite Hbπ. by apply pbrel_slice_elems.
  Qed.

  Lemma ltype_bown_obs {iv: bool} {col o 𝔄} (lt: lty 𝔄) k v p r bπ d g tid l :
    k ≠ UNone → lty_uniq_bor_ok k lt → lty_rok lt p r →
    prfn_mobs r -∗ ltype_obowncb col [] o false v iv lt 0 p r bπ d g tid l -∗
    ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (bπ π))⟩.
  Proof. intros. by iApply ltype_bown_obs_gen. Qed.
End bown_obs.

(** * The byte dependencies of a node (see [design_docs/byte-prophecies.md])

  The byte state of a node depends only on the variables of any reservation of its refinement
  ([prfn_bdep]): the bytes of the unblocked leaves, of the shared-blocked leaves, of the
  pointers and of the paddings are constant, a blocked leaf records the dependencies of its
  byte state ([uniq_blocked_owned_b], [uniq_blocked_fat_owned_b]). *)

Section bown_dep.
  Context `{!typeG Σ}.

  Lemma proph_dep_fmap_list {A} (bπs: list (proph A)) ζl :
    Forall (λ bπ, bπ ./ ζl) bπs → (λ π, (λ bπ, bπ π) <$> bπs) ./ ζl.
  Proof.
    intros HF π π' Heq. induction HF as [|bπ bπs Hd _ IH]; [done|]. rewrite /= (Hd π π' Heq).
    f_equal. apply IH.
  Qed.

  (** The tree of a leaf depends on what its bytes depend on. *)
  Lemma prfn_bdep_leaf {𝔄} (r: prfn 𝔄) (bπ: proph (list fbyte)) tπ :
    (∀ π, tπ π = bt_leaf (bπ π)) → prfn_bdep r bπ → prfn_bdep r tπ.
  Proof.
    intros Ht Hd ζl Hr. apply (proph_dep_eq_ext (λ π, bt_leaf (bπ π))); [|by intros π; rewrite Ht].
    apply (proph_dep_constr bt_leaf). by apply Hd.
  Qed.

  Lemma leaf_bown_dep {𝔄} {bk} c m (ty: type 𝔄) p r tπ d g tid l :
    bleaf (leaf_bownb bk c m ty p) r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.
  Proof.
    iIntros "(%bπ & %Ht & H)". iAssert ⌜prfn_bdep r bπ⌝%I with "[H]" as %Hd;
      [|iPureIntro; by eapply prfn_bdep_leaf].
    destruct r as [lr|]; [|by iDestruct "H" as "[]"].
    destruct p, c; rewrite /leaf_bownb;
      first [iDestruct "H" as (x fbs) "(_ & %Hb & _)"; iPureIntro; by eapply prfn_bdep_const
            |iDestruct "H" as "(_ & [%Hd _] & _)"; iPureIntro; by apply prfn_bdep_inl].
  Qed.

  Lemma rleaf_bown_dep {𝔄} c m (ty: type 𝔄) p r tπ d g tid l :
    bleaf (rleaf_bown c m ty p) r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.
  Proof.
    iIntros "(%bπ & %Ht & H)". iAssert ⌜prfn_bdep r bπ⌝%I with "[H]" as %Hd;
      [|iPureIntro; by eapply prfn_bdep_leaf].
    destruct r as [lr|]; [|by iDestruct "H" as "[]"].
    destruct p, c; rewrite /rleaf_bown;
      first [iDestruct "H" as (x fbs) "(_ & _ & %Hb & _)"; iPureIntro; by eapply prfn_bdep_const
            |iDestruct "H" as "(_ & %Hd & _)"; iPureIntro; by apply prfn_bdep_inl].
  Qed.

  (** The byte state of a pointer is constant. *)
  Lemma ptr_bcell_dep {𝔄} {bk} (r: prfn 𝔄) l l' pm tπ :
    ptr_bcellb bk l l' pm tπ ⊢ ⌜prfn_bdep r tπ⌝.
  Proof. iIntros "(%bs & %Hb & _)". iPureIntro. by eapply prfn_bdep_const. Qed.

  Definition bown_dep_stmt (o: bool) {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ col bk c v iv m p r tπ d g tid l, ltype_obowncb col bk o c v iv lt m p r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.

  Lemma fields_bown_dep {iv: bool} {o 𝔄l} {col bk} c v u m (lts: hlist lty 𝔄l) offsets ps rs tπs d g tid l :
    HForall (λ _ lt, bown_dep_stmt o lt) lts →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obowncb col bk o c (v && (u && b)) iv lt m) true lts)
      ps rs tπs d g tid l ⊢
    ⌜∀ ζl, pforall (λ _ r, prfn_rsv r ζl) rs → Forall (λ tπ, tπ ./ ζl) tπs⌝.
  Proof.
    intros IH. revert offsets ps rs tπs.
    induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros offsets ps rs tπs.
    { iIntros "->". iPureIntro. intros. constructor. }
    destruct offsets as [|o0 offsets]; [by iIntros "[]"|]. destruct tπs as [|tπ0 tπs]; [by iIntros "[]"|].
    destruct rs as [r0 rs]. iIntros "[H0 H]".
    iDestruct (Hlt with "H0") as %H0. iDestruct (IH' with "H") as %H.
    iPureIntro. intros ζl [Hr0 Hr]. constructor; [by apply H0|by apply H].
  Qed.

  Lemma elems_bown_dep {𝔅} (Φ: nat → prfn 𝔅 → proph btree → iProp Σ) es tπs :
    (∀ j e tπ, Φ j e tπ ⊢ ⌜prfn_bdep e tπ⌝) →
    ([∗ list] j ↦ e; tπ ∈ es; tπs, Φ j e tπ) ⊢
    ⌜∀ ζl, Forall (λ e, prfn_rsv e ζl) es → Forall (λ tπ, tπ ./ ζl) tπs⌝.
  Proof.
    revert Φ tπs. induction es as [|e es IH]; intros Φ tπs HΦ; iIntros "H".
    { iDestruct (big_sepL2_nil_inv_l with "H") as %->. iPureIntro. intros. constructor. }
    iDestruct (big_sepL2_cons_inv_l with "H") as (tπ tπs' ->) "[H1 H]".
    iDestruct (HΦ with "H1") as %H1. iDestruct (IH (λ j, Φ (S j)) with "H") as %H.
    { intros. apply HΦ. }
    iPureIntro. intros ζl Hr. apply Forall_cons in Hr as [??]. constructor; [by apply H1|by apply H].
  Qed.

  Lemma ltype_bown_dep_gen o {𝔄} (lt: lty 𝔄) : bown_dep_stmt o lt.
  Proof.
    revert o.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' IH|𝔄l L u lts IH|𝔅 ltc α IHc|𝔅l EL tyl i lt' IH|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte IHe|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros o col bk c v iv m p r tπ d g tid l; iIntros "H";
      try specialize (IH o); try specialize (IH1 o); try specialize (IH2 o);
      try specialize (IHc o); try specialize (IHo o); try specialize (IHa o);
      try (have {}IH := HForall_impl _ _ _ (λ _ _ H, H o) IH);
      try shrblk_ccase ltac:(fun Hn => destruct c;
        [iEval (cbn [ltype_obowncb]; rewrite Hn /=) in "H"; iDestruct "H" as "[_ H]"; by iApply (IHc with "H")
        |by iDestruct (ltype_bown_shrblk_facts with "H") as "(_ & $ & _)"]);
      try (destruct v; [by iApply (rleaf_bown_dep with "H")|by iApply (leaf_bown_dep with "H")]).
    - (* UniqLty: the pointer *)
      destruct r as [lr|[[l' r'] ξi]];
        [by destruct col, c; first [iDestruct "H" as "[[]|[]]"|iDestruct "H" as "[]"]|].
      destruct col; [iDestruct "H" as "[H|H]";
        [|rewrite /uniq_col_bnodeb; iDestruct "H" as "(_ & %tπ' & B & _)"; by iApply (ptr_bcell_dep with "B")]|];
        destruct c; iDestruct "H" as (tπ') "(B & _)"; by iApply (ptr_bcell_dep with "B").
    - (* OwnPtrLty: the pointer *)
      destruct r as [lr|[[l' bs0] r']]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπ') "(B & _)". by iApply (ptr_bcell_dep with "B").
    - (* GStructLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπs bs Htπ) "[F _]".
      iDestruct (fields_bown_dep with "F") as %HF; [done|]. iPureIntro. intros ζl Hr.
      apply prfn_rsv_struct in Hr. apply (proph_dep_eq_ext (struct_tree (struct_goffsets L u 𝔄l (prfn_pmeta (𝔄:=gstructₛ L u 𝔄l) (inr rs))) tπs bs));
        [|by intros π; rewrite Htπ].
      apply (proph_dep_constr (λ tl, bt_fill (struct_goffsets L u 𝔄l (prfn_pmeta (𝔄:=gstructₛ L u 𝔄l) (inr rs))) tl (inr <$> bs))
        (λ π, (λ tπ, tπ π) <$> tπs)), proph_dep_fmap_list. by apply HF.
    - (* SumLty *)
      destruct r as [lr|s]; [by iDestruct "H" as "[]"|].
      iEval (cbn [ltype_obowncb]; rewrite /sum_bnodeb) in "H".
      destruct (psum_proj i s) as [r'|] eqn:Hs; last first.
      { iDestruct "H" as "[]". }
      iDestruct "H" as (b1 b2 tπ' Htπ) "[_ C]". iDestruct (IH with "C") as %Hd.
      iPureIntro. intros ζl Hr. rewrite (psum_proj_Some _ _ _ Hs) in Hr.
      move: Hr. change (prfn_rsv (prfn_sum (EL:=EL) i r') ζl → tπ ./ ζl). rewrite prfn_rsv_sum.
      intros Hr. apply (proph_dep_eq_ext (λ π, bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)));
        [|by intros π; rewrite Htπ].
      apply (proph_dep_constr (λ t, bt_mid (inr <$> b1) t (inr <$> b2)) tπ'). by apply Hd.
    - (* ShrLty *)
      iDestruct "H" as "[H _]". by iApply (leaf_bown_dep with "H").
    - (* OfRes *)
      destruct r as [lr|]; [|by iDestruct "H" as "[]"].
      iDestruct "H" as (x fbs) "(_ & %Hb & _)". iPureIntro. by eapply prfn_bdep_const.
    - (* ResUniqLty *)
      destruct r as [lr|[[l' r'] ξi]]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[B _]". by iApply (ptr_bcell_dep with "B").
    - (* Moved *)
      destruct r as [lr|]; [|by iDestruct "H" as "[]"].
      iDestruct "H" as (bs fbs Hb) "_". iPureIntro. by eapply prfn_bdep_const.
    - (* SliceLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπs Htπ) "E".
      iDestruct (elems_bown_dep with "E") as %HE; [intros; apply IHe|].
      iPureIntro. intros ζl Hr. apply (proph_dep_eq_ext (elems_tree tπs)); [|by intros π; rewrite Htπ].
      apply (proph_dep_constr bt_concat (λ π, (λ tπ, tπ π) <$> tπs)), proph_dep_fmap_list. by apply HE.
    - (* ArrayLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hlen tπs Htπ) "E".
      iDestruct (elems_bown_dep with "E") as %HE; [intros; apply IH|].
      iPureIntro. intros ζl Hr. apply (proph_dep_eq_ext (elems_tree tπs)); [|by intros π; rewrite Htπ].
      apply (proph_dep_constr bt_concat (λ π, (λ tπ, tπ π) <$> tπs)), proph_dep_fmap_list. by apply HE.
    - (* ConcatLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hpx tπ1 tπ2 Htπ) "[C1 C2]".
      iDestruct (IH1 with "C1") as %H1. iDestruct (IH2 with "C2") as %H2.
      iPureIntro. intros ζl Hr. simpl in Hr.
      have D1 := H1 ζl (proj2 (prfn_rsv_slice_join _ _ _) (Forall_take _ _ _ Hr)).
      have D2 := H2 ζl (proj2 (prfn_rsv_slice_join _ _ _) (Forall_drop _ _ _ Hr)).
      intros π π' Heq. rewrite !Htπ. by rewrite (D1 π π' Heq) (D2 π π' Heq).
    - (* AsSliceLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[C _]". iDestruct (IH with "C") as %Hd.
      iPureIntro. intros ζl Hr. apply Hd. simpl.
      apply prfn_rsv_struct, (pforall_parray_to_list (λ _ r, prfn_rsv r ζl)) in Hr. done.
    - (* UnionLty: the tree depends on those of the valid fields ([union_tdep]) *)
      iEval (cbn [ltype_obowncb]) in "H".
      iDestruct (union_cnode_cases _ _ _ (λ 𝔅 lt bk', ltype_obowncb col bk' o c false false lt m) with "H")
        as (rc rs γ fbs tπs ->) "[%Hf C]".
      destruct Hf as (Hpat & _ & _ & _ & _ & Hdep & _).
      iDestruct (big_sepL_pure_ok _ _ (λ j, ∀ rj, rs -!! j = Some rj → prfn_bdep rj (tπs j)) with "C")
        as %Hc.
      { intros j _. cbn beta. destruct (ults +!! j) as [lt|] eqn:Ej; last first.
        { iIntros "_". iPureIntro. intros rj Hj. exfalso.
          have := proj1 (proj1 (upat_p_eq _ _) Hpat j) (mk_is_Some _ _ Hj). rewrite Ej. by intros [? ?]. }
        destruct (rs -!! j) as [rj|] eqn:Hj; [|by iIntros "_ %"].
        iIntros "Cj". iDestruct (HForall_hlookup _ _ j IH lt Ej with "Cj") as %Hd.
        iPureIntro. by intros ? [= <-]. }
      iPureIntro. intros ζl Hr. rewrite prfn_rsv_union_all in Hr. apply Hdep. intros j Hj.
      destruct (proj2 (upat_vm rs ults j Hpat) Hj) as [rj Erj].
      apply (Hc j (elem_of_fin_enum j) rj Erj). by apply (Hr j).
    - (* OpenedLty *)
      destruct c; [rewrite /opened_cbnode|rewrite /opened_bnode; destruct p; try done];
        iDestruct "H" as "[_ H]"; by iApply IHo.
    - (* DropBlocked *)
      destruct r as [lr|]; [|by iDestruct "H" as "[]"].
      iDestruct "H" as (fbs Hb) "_". iPureIntro. by eapply prfn_bdep_const.
    - (* AsArrayLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as ([Hk0 Hes]) "C". iDestruct (IHa with "C") as %Hd.
      iPureIntro. intros ζl Hr. apply Hd. simpl in Hr.
      apply arr_split_rsv_r; [by apply arr_join_fit|]. by rewrite Hes.
    - (* SumAnyLty *)
      iRevert "H". sumany_case r j r' IHs IHj. iIntros "H".
      iDestruct "H" as (b1 b2 tπ' Htπ) "(_ & _ & C)". iDestruct (IHj with "C") as %Hd.
      iPureIntro. intros ζl. rewrite prfn_rsv_sum.
      intros Hr. apply (proph_dep_eq_ext (λ π, bt_mid (inr <$> b1) (tπ' π) (inr <$> b2)));
        [|by intros π; rewrite Htπ].
      apply (proph_dep_constr (λ t, bt_mid (inr <$> b1) t (inr <$> b2)) tπ'). by apply Hd.
    - (* MaybeMoved *)
      rewrite ltype_obownb_maybe_moved. iDestruct "H" as (b) "[_ H]".
      destruct b; [by iApply IHMo|by iApply IHMm].
    - (* SliceAtLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[_ (%tπs & %Htπ & E)]".
      iDestruct (elems_bown_dep with "E") as %HE;
        [intros; cbn beta; case_decide; [apply IHX|apply IHS]|].
      iPureIntro. intros ζl Hr. apply (proph_dep_eq_ext (elems_tree tπs)); [|by intros π; rewrite Htπ].
      apply (proph_dep_constr bt_concat (λ π, (λ tπ, tπ π) <$> tπs)), proph_dep_fmap_list. by apply HE.
  Qed.

  Lemma ltype_bown_dep {iv: bool} {col o 𝔄} (lt: lty 𝔄) c v m p r tπ d g tid l :
    ltype_obowncb col [] o c v iv lt m p r tπ d g tid l ⊢ ⌜prfn_bdep r tπ⌝.
  Proof. apply ltype_bown_dep_gen. Qed.
End bown_dep.

(** * The lengths and the pins of the byte tree of a node
  ([design_docs/union-cells-and-byte-prophecies.md], §5)

  The byte state of a node of a refinement whose unblocked leaves are at their current
  values ([lty_rok]) has bytes of a pure length ([prfn_blen]: the size of a sized type, the
  number of elements times their size for a slice of sized elements), and it is pinned at the
  prophetic leaves (the blocked leaves, [uniq_blocked_owned_b]) to their byte prophecies
  ([prfn_bpins_t]). *)

Lemma length_concat_const {A} n (ls: list (list A)) :
  Forall (λ l, length l = n) ls → length (concat ls) = (length ls * n)%nat.
Proof. induction 1 as [|l ls Hl _ IH]; [done|]. rewrite /= length_app IH Hl. lia. Qed.

Lemma pall_list_and {A B} {F: A → Type} (P Q: ∀ X, F X → B → Prop) (d: B) {Xl}
    (xs: plist F Xl) bs :
  pall_list (λ X x b, P X x b ∧ Q X x b) d xs bs → pall_list P d xs bs ∧ pall_list Q d xs bs.
Proof.
  revert bs. induction Xl as [|X Xl IH]; intros bs; [done|]. destruct xs as [x xs].
  intros [[HP HQ] Hr]. destruct (IH xs (tail bs) Hr). done.
Qed.

Lemma pall_list_blen {𝔄l} (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) (ts: list btree) :
  length ts = length 𝔄l → Forall (λ 𝔄, syn_sized 𝔄) 𝔄l →
  pall_list (λ X r t, prfn_blen r (bt_bytes t)) (bt_leaf []) rs ts →
  Forall2 (λ 𝔄 t, length (bt_bytes t) = syn_bsize 𝔄) 𝔄l ts.
Proof.
  revert ts. induction 𝔄l as [|𝔄 𝔄l IH]; intros ts Hl Hs H; [destruct ts; [constructor|done]|].
  destruct ts as [|t ts]; [done|]. destruct rs as [r rs]. destruct H as [Hb H].
  apply Forall_cons in Hs as [Hs0 Hs]. constructor; [by eapply prfn_blen_sized|].
  apply (IH rs); [simpl in Hl; lia|done|done].
Qed.

(** The pins of an array, as those of the slice of its elements. *)
Lemma prfn_bpins_t_slice_of_array {𝔅} n (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔅)) t π :
  prfn_bpins_t (𝔄:=arrayₛ n 𝔅) (inr rs) t π → prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr (parray_to_list rs)) t π.
Proof.
  rewrite /= struct_offsets_array /array_offsets. intros H _.
  have G: ∀ k (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔅)),
    pall_offset (λ X o (r': prfn X), prfn_bpins_t r' (tslice o X t) π)
      ((λ i, i * syn_bsize 𝔅)%nat <$> seq k n) rs →
    ∀ j e, parray_to_list rs !! j = Some e → prfn_bpins_t e (tslice ((k + j) * syn_bsize 𝔅) 𝔅 t) π.
  { clear rs H. induction n as [|n IH]; intros k rs' Hrs; [by destruct rs'|]. destruct rs' as [r rs'].
    rewrite parray_to_list_cons. destruct Hrs as [H0 Hrs]. intros [|j] e; simpl.
    - intros [= <-]. by rewrite Nat.add_0_r.
    - intros Hj. rewrite Nat.add_succ_r. exact (IH (S k) rs' Hrs j e Hj). }
  intros j e Hj. exact (G 0 rs H j e Hj).
Qed.

Lemma prfn_bpins_t_arr_split {𝔄 k} (r: prfn (arrayₛ k 𝔄)) t π :
  prfn_bpins_t r t π → prfn_bpins_t (𝔄:=sliceₛ 𝔄) (inr (arr_split r)) t π.
Proof.
  destruct r as [[x|x₀ f fb]|rs]; cbn [arr_split].
  - intros _ _ j e. rewrite list_lookup_fmap. destruct (_ !! j); [|done]. intros [= <-].
    apply prfn_bpins_t_in.
  - rewrite prfn_bpins_t_inl /=. intros Ht _ j e. rewrite list_lookup_imap.
    destruct (_ !! j); [|done]. intros [= <-]. rewrite prfn_bpins_t_inl /=. by rewrite Ht.
  - apply prfn_bpins_t_slice_of_array.
Qed.

(** * The positions at which the pins of a node hold

  The pins of a node ([ltype_bown_pin_pok_gen]) need the kind of position of its nodes in its
  own region only: [lty_pok] is [lty_uniq_bor_ok] without the pointees of the pointer nodes
  (whose bytes are in another region), and with the resolved unique borrows at any position
  that is not fat. *)
Section bown_pok.
  Context `{!typeG Σ}.

  Definition lty_pknode (k: ukind) {𝔄} (lt: lty 𝔄) : Prop :=
    match lt with
    | ResUniqLty _ _ => match k with UTail | UESl => False | _ => True end
    | _ => lty_bknode k lt
    end.

  Fixpoint lty_pok (k: ukind) {𝔄} (lt: lty 𝔄) {struct lt} : Prop :=
    lty_pknode k lt ∧
    match lt with
    | ShrBlocked lt' _ => lty_pok (if lty_ushapeb lt' then k else uk_in k) lt'
    | SumLty _ _ _ lt' => lty_pok (uk_in k) lt'
    | GStructLty _ u lts => (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_pok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts
    | SliceLty lt' | ArrayLty _ lt' => lty_pok (uk_in k) lt'
    | SliceAtLty lt' _ lt_x => lty_pok (uk_in k) lt' ∧ lty_pok (uk_in k) lt_x
    | ConcatLty l r _ => lty_pok (uk_slice k) l ∧ lty_pok (uk_slice k) r
    | AsSliceLty _ _ lt' => lty_pok (uk_slice k) lt'
    | AsArrayLty _ _ _ lt' => lty_pok (uk_in k) lt'
    | UnionLty _ _ lts => foldr and True
        (hcmap (λ _ ol, match ol with Some lt => lty_pok (uk_in k) lt | None => True end) lts)
    | OpenedLty lt' _ _ _ => lty_pok k lt'
    | SumAnyLty _ lts => foldr and True (hcmap (λ _ lt, lty_pok (uk_in k) lt) lts)
    | _ => True
    end.

  Fixpoint ltys_pok (k: ukind) (u: bool) {𝔄l} (lts: hlist lty 𝔄l) : Prop :=
    match lts with
    | +[] => True
    | lt' +:: lts' => lty_pok (uk_field k u (hnilb lts')) lt' ∧ ltys_pok k u lts'
    end.

  Lemma ltys_pok_fix k u {𝔄l} (lts: hlist lty 𝔄l) :
    (fix go {𝔅l} (lts: hlist lty 𝔅l) : Prop :=
        match lts with
        | +[] => True
        | lt' +:: lts' => lty_pok (uk_field k u (hnilb lts')) lt' ∧ go lts'
        end) _ lts = ltys_pok k u lts.
  Proof. induction lts; simpl; by rewrite ?IHlts. Qed.

  Lemma lty_pok_struct k {𝔄l} L u (lts: hlist lty 𝔄l) :
    lty_pok k (GStructLty L u lts) ↔ lty_uknode k (GStructLty L u lts) ∧ ltys_pok k u lts.
  Proof. cbn [lty_pok]. by rewrite ltys_pok_fix. Qed.

  Lemma lty_pok_node k {𝔄} (lt: lty 𝔄) : lty_pok k lt → lty_pknode k lt.
  Proof. destruct lt; by intros [? _]. Qed.

  Lemma lty_bknode_pknode k {𝔄} (lt: lty 𝔄) : lty_bknode k lt → lty_pknode k lt.
  Proof. intros H. destruct lt; try exact H. destruct k; simpl in *; tauto. Qed.

  Lemma lty_uniq_bor_ok_pok k {𝔄} (lt: lty 𝔄) : lty_uniq_bor_ok k lt → lty_pok k lt.
  Proof.
    revert k. induction 𝔄, lt as [| | |𝔄 n lt IH|𝔄l L u lts IH|𝔄 lt α IH|𝔄l EL tyl i lt IH| | | | |𝔄 lte IHe|𝔄 n lt IH|𝔄 l r px IHl IHr|𝔄 n ? ty lt IH|𝔄l UL tyl ults IHu|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros k [Hn H]; (split; [by apply lty_bknode_pknode|]); try done;
      try (by apply IH); try (by apply IHe); try (by apply IHo); try (by apply IHa).
    - rewrite ltys_pok_fix. rewrite ltys_bok_fix in H. clear Hn. revert H.
      induction IH as [|𝔄 𝔄l lt lts Hlt _ IHl]; [done|]. intros (H1 & H2).
      split; [by apply Hlt|by apply IHl].
    - destruct H. split; [by apply IHl|by apply IHr].
    - revert H. apply (uchildren_impl _ _ _ _ IHu). intros ?? H. by apply H.
    - revert H. rewrite !foldr_and_hcmap !HForall_hlookup_iff. intros H j.
      by apply (HForall_hlookup _ _ j IHs), H.
    - destruct H as [H1 H2]. split; [by apply IHS|by apply IHX].
  Qed.

  Lemma lty_pok_rsshape {𝔄} (lt: lty 𝔄) : lty_pok UESl lt → lty_rsshape lt.
  Proof.
    induction 𝔄, lt using lty_ind'; try (by intros [[] _]); try done.
    simpl. intros [_ [H1 H2]]. split; [by apply IHlt1|by apply IHlt2].
  Qed.

  Local Lemma ltype_bown_uin_sized_pnode {iv: bool} {col o 𝔄} {bk} (lt: lty 𝔄) m p r bπ d g tid l :
    lty_pknode UIn lt → lty_openedb lt = false →
    ltype_obowncb col bk o false false iv lt m p r bπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    intros Hu Ho. destruct lt; try by apply ltype_bown_uin_sized_node.
    iIntros "_". iPureIntro. done.
  Qed.

  Lemma ltype_bown_uin_sized_pok {iv: bool} {col o 𝔄} {bk} (lt: lty 𝔄) m p r bπ d g tid l :
    lty_pok UIn lt → ltype_obowncb col bk o false false iv lt m p r bπ d g tid l ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    revert iv p r bπ. induction 𝔄, lt using lty_ind'; intros iv p r bπ Hb;
      try (iApply ltype_bown_uin_sized_pnode; [by apply lty_pok_node|done]).
    iIntros "H". rewrite /= /opened_bnode. destruct p; try (by iDestruct "H" as "[]").
    iDestruct "H" as "[_ H]". iApply (IHlt with "H"). by destruct Hb.
  Qed.

  Lemma fields_bown_sized_pok {iv: bool} {col o 𝔄l} {bk} k v u m (lts: hlist lty 𝔄l) offsets ps rs bπs d g tid l :
    k ≠ UNone → ltys_pok k u lts →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obowncb col bk o false (v && (u && b)) iv lt m) true lts)
      ps rs bπs d g tid l ⊢ ⌜Forall (λ 𝔄, Sized 𝔄) (if u then removelast 𝔄l else 𝔄l)⌝.
  Proof.
    intros Hk. revert offsets ps rs bπs.
    induction lts as [|𝔅 𝔅l lt lts IH]; intros offsets ps rs bπs Hus; [iIntros "_"; iPureIntro; destruct u; constructor|].
    destruct Hus as (Hu & Hus). iIntros "H".
    destruct offsets as [|o0 offsets]; [done|]. destruct bπs as [|bπ0 bπs]; [done|].
    destruct rs as [r0 rs]. iDestruct "H" as "[H0 H]".
    destruct lts as [|𝔅' 𝔅l' lt2 lts'].
    - destruct u; [iPureIntro; constructor|]. iEval (rewrite /= andb_false_r) in "H0".
      iDestruct (ltype_bown_uin_sized_pok lt with "H0") as %Hs0.
      { rewrite -(uk_field_uin k false true) //. }
      iPureIntro. by constructor.
    - iEval (rewrite /= !andb_false_r) in "H0".
      iDestruct (ltype_bown_uin_sized_pok lt with "H0") as %Hs0.
      { rewrite -(uk_field_uin k u false) //; by rewrite andb_false_r. }
      iDestruct (IH offsets (tail ps) rs bπs Hus with "H") as %Hrest.
      iPureIntro. destruct u; by constructor.
  Qed.
End bown_pok.

(** The exactness of an array, as that of the slice of its elements. *)
Section bown_pins.
  Context `{!typeG Σ}.

  (** The lengths and the pins of a leaf: those of its bytes. *)
  Lemma bleaf_pin {𝔄} (r: prfn 𝔄) (bπ: proph (list fbyte)) tπ :
    (∀ π, tπ π = bt_leaf (bπ π)) →
    (∀ π, prfn_blen r (bπ π) ∧ prfn_bpins_t r (bt_leaf (bπ π)) π) →
    ∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π.
  Proof. intros Ht H π. rewrite Ht. apply H. Qed.

  Lemma leaf_bown_pin {𝔄} {bk} m (ty: type 𝔄) p r tπ d g tid l :
    leaf_rok p r → bleaf (leaf_bownb bk false m ty p) r tπ d g tid l ⊢
      ⌜∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π⌝.
  Proof.
    iIntros (Hr) "(%bπ & %Ht & H)". iApply (bi.pure_mono _ _ (bleaf_pin r bπ tπ Ht)).
    destruct r as [lr|]; [|done].
    iAssert ⌜∀ π, (syn_sized 𝔄 → length (bπ π) = syn_bsize 𝔄) ∧ place_rfn_bpin_at lr (bπ π) π⌝%I
      with "[H]" as %Hlp.
    - destruct p; simpl in Hr; rewrite /leaf_bownb;
        try (destruct Hr as [x [= ->]]; iDestruct "H" as (x' fbs) "(_ & %Hb & B & _)";
          iDestruct (bkfrz_length with "B") as %Hl; iPureIntro; intros π; rewrite Hb;
          split; [by intros _|done]).
      + iDestruct "H" as "(_ & _ & %Hl & %Hp & _)". iPureIntro. intros π.
        split; [intros _; apply Hl|]. destruct lr; [done|apply Hp].
      + destruct Hr as [x [= ->]]. iDestruct "H" as (x' fbs) "(_ & %Hb & [%Hp _] & _)".
        iPureIntro. intros π. rewrite Hb. split; [|done]. intros _. apply Hp.
    - iPureIntro. intros π. destruct (Hlp π) as [H1 H2].
      split; [by apply prfn_blen_inl|by rewrite prfn_bpins_t_inl].
  Qed.

  Lemma rleaf_bown_pin {𝔄} m (ty: type 𝔄) p r tπ d g tid l :
    leaf_rok p r → bleaf (rleaf_bown false m ty p) r tπ d g tid l ⊢
      ⌜∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π⌝.
  Proof.
    iIntros (Hr) "(%bπ & %Ht & H)". iApply (bi.pure_mono _ _ (bleaf_pin r bπ tπ Ht)).
    destruct r as [lr|]; [|done].
    iAssert ⌜∀ π, (syn_sized 𝔄 → length (bπ π) = syn_bsize 𝔄) ∧ place_rfn_bpin_at lr (bπ π) π⌝%I
      with "[H]" as %Hlp.
    - destruct p; simpl in Hr; rewrite /rleaf_bown;
        try (destruct Hr as [x [= ->]]; iDestruct "H" as (x' fbs) "(_ & _ & %Hb & B & _)";
          iDestruct (vbytes_frz_length with "B") as %Hl; iPureIntro; intros π; rewrite Hb;
          split; [|done]; intros Hs; have ?: Sized 𝔄 := Hs;
          by rewrite Hl ty_vsize_sized ty_bsize_eq).
      + iDestruct "H" as "(_ & _ & %Hl & %Hp & _)". iPureIntro. intros π.
        split; [intros Hs; by rewrite Hl syn_vbsize_sized|]. destruct lr; [done|apply Hp].
      + destruct Hr as [x [= ->]]. iDestruct "H" as (x' fbs) "(_ & _ & %Hb & [%Hp _] & _)".
        iPureIntro. intros π. rewrite Hb. split; [|done]. intros Hs. by rewrite Hp syn_vbsize_sized.
    - iPureIntro. intros π. destruct (Hlp π) as [H1 H2].
      split; [by apply prfn_blen_inl|by rewrite prfn_bpins_t_inl].
  Qed.

  Lemma ptr_bcell_len {𝔅} {bk} (l l': thin_ptr) (r': prfn 𝔅) tπ :
    ptr_bcellb bk l l' (prfn_pmeta r') tπ ⊢
    ⌜∀ π, length (bt_bytes (tπ π)) = mty_size (ptr_mty (syn_kind 𝔅))⌝.
  Proof.
    iIntros "(%bs & %Hbs & H)". rewrite ptr_vcell_atb_eq. iDestruct "H" as "(_ & %Hpv & _)". iPureIntro. intros π.
    rewrite Hbs /= length_fmap (ptr_vbytes_length _ _ _ Hpv) /prfn_pmeta syn_kind_pmeta. done.
  Qed.

  Lemma big_sepL2_pure_lookup {A B} (Φ: nat → A → B → iProp Σ) (P: nat → A → B → Prop) xs ys :
    (∀ j x y, xs !! j = Some x → ys !! j = Some y → Φ j x y ⊢ ⌜P j x y⌝) →
    ([∗ list] j ↦ x; y ∈ xs; ys, Φ j x y) ⊢
      ⌜length xs = length ys ∧ ∀ j x y, xs !! j = Some x → ys !! j = Some y → P j x y⌝.
  Proof.
    iIntros (HΦ) "H". iDestruct (big_sepL2_length with "H") as %Hl. iSplit; [done|].
    iIntros (j x y Hx Hy). iDestruct (big_sepL2_lookup with "H") as "Hj"; [done|done|].
    by iApply HΦ.
  Qed.

  Lemma elems_pins {𝔅} (es: list (prfn 𝔅)) (tπs: list (proph btree)) π :
    length es = length tπs →
    (∀ j e tπ, es !! j = Some e → tπs !! j = Some tπ →
       (syn_sized 𝔅 → length (bt_bytes (tπ π)) = syn_bsize 𝔅) ∧ prfn_bpins_t e (tπ π) π) →
    prfn_blen (𝔄:=sliceₛ 𝔅) (inr es) (bt_bytes (elems_tree tπs π)) ∧
    prfn_bpins_t (𝔄:=sliceₛ 𝔅) (inr es) (elems_tree tπs π) π.
  Proof.
    intros Hl H.
    have HF : syn_sized 𝔅 → Forall (λ t, length (bt_bytes t) = syn_bsize 𝔅) ((λ tπ, tπ π) <$> tπs).
    { intros Hs. apply Forall_lookup=> j t. rewrite list_lookup_fmap.
      destruct (tπs !! j) as [tπ|] eqn:Hb; [|done]. intros [= <-].
      destruct (lookup_lt_is_Some_2 es j) as [e He]; [apply lookup_lt_Some in Hb; lia|].
      by apply (H j e tπ). }
    split.
    - intros [Hs| ->]; [|destruct tπs; [done|discriminate Hl]].
      rewrite /elems_tree /= (length_concat_const (syn_bsize 𝔅)).
      + by rewrite !length_fmap Hl.
      + apply Forall_fmap. by apply HF.
    - destruct (decide (syn_sized 𝔅)) as [Hs|Hs]; [|by intros ?].
      apply prfn_bpins_t_slice_concat; [by apply HF|by rewrite length_fmap|].
      apply Forall2_lookup=> j. destruct (es !! j) as [e|] eqn:He.
      + destruct (lookup_lt_is_Some_2 tπs j) as [tπ Hb]; [apply lookup_lt_Some in He; lia|].
        rewrite list_lookup_fmap Hb /=. constructor. by apply (H j e tπ).
      + have Hb : tπs !! j = None by apply lookup_ge_None; apply lookup_ge_None in He; lia.
        rewrite list_lookup_fmap Hb. constructor.
  Qed.

  Definition bown_pin_stmt (o: bool) {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ col bk k v iv m p r tπ d g tid l, k ≠ UNone → lty_uniq_bor_ok k lt → lty_rok lt p r →
      ltype_obowncb col bk o false v iv lt m p r tπ d g tid l ⊢
      ⌜∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π⌝.

  Definition bown_pin_pok_stmt (o: bool) {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ col bk k v iv m p r tπ d g tid l, k ≠ UNone → lty_pok k lt → lty_rok lt p r →
      ltype_obowncb col bk o false v iv lt m p r tπ d g tid l ⊢
      ⌜∀ π, prfn_blen r (bt_bytes (tπ π)) ∧ prfn_bpins_t r (tπ π) π⌝.

  Lemma fields_bown_pin {iv: bool} {o 𝔄l} {col bk} k v u m (lts: hlist lty 𝔄l) offsets ps rs tπs d g tid l :
    HForall (λ _ lt, bown_pin_pok_stmt o lt) lts →
    k ≠ UNone → ltys_pok k u lts → ltys_rok lts ps rs →
    fields_bnode offsets (hmap_lastb (λ _ b lt, ltype_obowncb col bk o false (v && (u && b)) iv lt m) true lts)
      ps rs tπs d g tid l ⊢
    ⌜length tπs = length 𝔄l ∧ ∀ π, pall_list (λ X r t, prfn_blen r (bt_bytes t) ∧ prfn_bpins_t r t π)
      (bt_leaf []) rs ((λ tπ, tπ π) <$> tπs)⌝.
  Proof.
    intros IH Hk. revert offsets ps rs tπs.
    induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; intros offsets ps rs tπs Hu Hr.
    { iIntros (->). done. }
    destruct offsets as [|o0 offsets]; [by iIntros "[]"|]. destruct tπs as [|tπ0 tπs]; [by iIntros "[]"|].
    destruct rs as [r0 rs]. destruct Hu as (Hu0 & Hus). destruct Hr as [Hr0 Hrs].
    iIntros "[H0 H]".
    iDestruct (Hlt with "H0") as %H0; [by apply uk_field_nnone|done|done|].
    destruct lts as [|𝔅' 𝔅l' lt2 lts'].
    - iDestruct "H" as %->. iPureIntro. split; [done|]. intros π. by split; [apply H0|].
    - iDestruct (IH' offsets (tail ps) rs tπs with "H") as %[Hl H]; [done|done|].
      iPureIntro. split; [by rewrite /= Hl|]. intros π. split; [apply H0|apply H].
  Qed.

  Lemma ltype_bown_pin_pok_gen o {𝔄} (lt: lty 𝔄) : bown_pin_pok_stmt o lt.
  Proof.
    revert o.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' IH|𝔄l L u lts IH|𝔅 ty α|𝔅l EL tyl i lt' IH|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte IHe|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros o col bk k v iv m p r tπ d g tid l Hk Hu Hr; iIntros "H"; simpl in Hr;
      try specialize (IH o); try specialize (IH1 o); try specialize (IH2 o);
      try specialize (IHo o); try specialize (IHa o);
      try (have {}IH := HForall_impl _ _ _ (λ _ _ H, H o) IH);
      try shrblk_ccase ltac:(fun Hn =>
        by iDestruct (ltype_bown_shrblk_facts with "H") as "(_ & _ & $ & _)"); simpl in Hr;
      try (destruct v; [by iApply (rleaf_bown_pin with "H")|by iApply (leaf_bown_pin with "H")]);
      try (exfalso; destruct k; by destruct Hu as [[] _]).
    - (* UniqLty *)
      destruct r as [lr|[[l' r'] ξi]];
        [by destruct col; first [iDestruct "H" as "[[]|[]]"|iDestruct "H" as "[]"]|].
      iAssert (ptr_bcellb bk l l' (prfn_pmeta r') tπ)%I with "[H]" as "B".
      { destruct col; [iDestruct "H" as "[H|H]";
          [|rewrite /uniq_col_bnodeb; by iDestruct "H" as "(_ & %tπ' & $ & _)"]|];
          by iDestruct "H" as (tπ') "($ & _)". }
      iDestruct (ptr_bcell_len with "B") as %Hl.
      iPureIntro. intros π. split; [|done]. intros _. by rewrite Hl syn_bsize_uniq_bor.
    - (* OwnPtrLty: the pointer (the pointee has its own byte state) *)
      destruct r as [lr|[[l' bs0] r']]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπ') "(B & _)". iDestruct (ptr_bcell_len with "B") as %Hl.
      iPureIntro. intros π. split; [intros _; by rewrite Hl syn_bsize_box|done].
    - (* GStructLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπs bs Htπ) "[F P]".
      apply lty_pok_struct in Hu as [Hn Hus].
      apply (lty_rok_struct _ _) in Hr.
      destruct u.
      + iDestruct (struct_vpad_atb_ok with "P") as %[Hbs _]. iPureIntro. intros π. split; [|done].
        rewrite prfn_blen_struct Htπ /struct_tree /= length_fill_fields length_fmap Hbs. done.
      + iDestruct (bi.persistent_entails_r _ _ (fields_bown_sized_pok k v false m lts _ _ _ _ _ _ _ _ Hk Hus)
          with "F") as "[F %Hsz]".
        iDestruct (struct_vpad_atb_ok with "P") as %[Hbs _].
        iDestruct (fields_bown_pin with "F") as %[Hl HF]; [done|done|done|done|].
        iPureIntro. intros π. destruct (pall_list_and _ _ _ _ _ (HF π)) as [H1 H2].
        have Hf2 := pall_list_blen _ _ (eq_trans (length_fmap _ _) Hl)
          (Forall_impl _ _ _ Hsz (λ _ H, H)) H1.
        rewrite Htπ /struct_tree. split.
        * rewrite prfn_blen_struct /= length_fill_fields length_fmap Hbs. by rewrite syn_bsize_struct.
        * by apply prfn_bpins_t_struct_fill.
    - (* SumLty *)
      destruct r as [lr|s]; [by iDestruct "H" as "[]"|].
      iEval (cbn [ltype_obowncb]; rewrite /sum_bnodeb) in "H".
      destruct (psum_proj i s) as [r'|] eqn:Hs; last first.
      { iDestruct "H" as "[]". }
      iDestruct "H" as (b1 b2 tπ' Htπ) "[R C]". rewrite enum_rest_atb_eq. iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      have Hui : lty_pok UIn lt' by rewrite -Hk'.
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized_pok lt' _ _ _ _ _ _ _ _ Hui)
        with "C") as "[C %Hsz]".
      iDestruct (IH col bk (uk_in k) false _ m with "C") as %Hc; [by rewrite Hk'|done|done|].
      iPureIntro. intros π. destruct (Hc π) as [Hl Hp].
      have Hl' := prfn_blen_sized _ _ Hsz Hl.
      rewrite Htπ (psum_proj_Some _ _ _ Hs).
      change (inr (pinj i r')) with (prfn_sum (EL:=EL) i r'). destruct Hrest as (Hb1 & Hb2 & _). split.
      + intros _. rewrite syn_bsize_enum /= !length_app !length_fmap Hl'. lia.
      + by apply prfn_bpins_t_sum_fill.
    - (* ShrLty *)
      iDestruct "H" as "[H _]". by iApply (leaf_bown_pin with "H").
    - (* OfRes *)
      destruct Hr as [x ->]. iDestruct "H" as (x' fbs) "(_ & %Hb & B & _)".
      iDestruct (bkfrz_length with "B") as %Hlb. iPureIntro. intros π.
      rewrite Hb. split; [apply prfn_blen_inl; by intros _|apply prfn_bpins_t_in].
    - (* ResUniqLty *)
      destruct r as [lr|[[l' r'] ξi]]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "(B & _)". iDestruct (ptr_bcell_len with "B") as %Hl.
      iPureIntro. intros π. split; [|done]. intros _. by rewrite Hl syn_bsize_uniq_bor.
    - (* Moved *)
      destruct Hr as [x ->]. iDestruct "H" as (bs fbs Hb Hw) "_".
      iPureIntro. intros π. rewrite Hb. split; [|apply prfn_bpins_t_in].
      apply prfn_blen_inl. intros Hs. eapply pbrel_slength; [done|]. exact (Hw π).
    - (* SliceLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπs Htπ) "E". destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π,
        (syn_sized 𝔅 → length (bt_bytes (tπ π)) = syn_bsize 𝔅) ∧ prfn_bpins_t e (tπ π) π)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L".
        iDestruct (IHe true _ bk (uk_in k) false _ m with "L") as %Hc;
          [by rewrite Hk'|done|by eapply Hr|].
        iPureIntro. intros π. destruct (Hc π) as [H1 H2]. split; [|done].
        intros Hs. by apply (prfn_blen_sized e). }
      iPureIntro. intros π. rewrite Htπ. apply elems_pins; [done|].
      intros j e tπ' He Hb. exact (HE j e tπ' He Hb π).
    - (* ArrayLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hlen tπs Htπ) "E". destruct Hu as [_ Hu'].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π,
        (syn_sized 𝔅 → length (bt_bytes (tπ π)) = syn_bsize 𝔅) ∧ prfn_bpins_t e (tπ π) π)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L".
        iDestruct (IH col bk (uk_in k) false _ m with "L") as %Hc; [by rewrite Hk'|done| |].
        { apply Hr. rewrite take_ge //. lia. }
        iPureIntro. intros π. destruct (Hc π) as [H1 H2]. split; [|done].
        intros Hs. by apply (prfn_blen_sized e). }
      iPureIntro. intros π. rewrite Htπ. apply elems_pins; [done|].
      intros j e tπ' He Hb. exact (HE j e tπ' He Hb π).
    - (* ConcatLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (Hpx tπ1 tπ2 Htπ) "[C1 C2]". destruct Hu as [_ [Hu1 Hu2]].
      have Hk' : uk_slice k = UESl by destruct k.
      rewrite Hk' in Hu1 Hu2.
      have Hq1 := lty_pok_rsshape _ Hu1. have Hq2 := lty_pok_rsshape _ Hu2.
      destruct (Hr (lty_rsshape_rpshape _ Hq1) (lty_rsshape_rpshape _ Hq2)) as [Hr1 Hr2].
      rewrite (lty_rsshape_rshape _ Hq1) /= in Hr1. rewrite (lty_rsshape_rshape _ Hq2) /= in Hr2.
      iEval (rewrite (lty_rsshape_rshape _ Hq1) /=) in "C1".
      iEval (rewrite (lty_rsshape_rshape _ Hq2) /=) in "C2".
      iDestruct (IH1 col bk UESl true _ m with "C1") as %H1; [done|done|done|].
      iDestruct (IH2 col bk UESl true _ m with "C2") as %H2; [done|done|done|].
      iPureIntro. intros π. destruct (H1 π) as [Hl1 Hp1], (H2 π) as [Hl2 Hp2].
      simpl in Hl1, Hl2. rewrite Htπ. split.
      + intros Hs.
        have Hs1 : syn_sized 𝔅 ∨ take (px_len px (length es)) es = [] by destruct Hs as [?| ->]; [left|right; rewrite ?take_nil ?drop_nil].
        have Hs2 : syn_sized 𝔅 ∨ drop (px_len px (length es)) es = [] by destruct Hs as [?| ->]; [left|right; rewrite ?take_nil ?drop_nil].
        rewrite /= length_app (Hl1 Hs1) (Hl2 Hs2) -Nat.mul_add_distr_r -length_app.
        by rewrite take_drop.
      + rewrite -{1}(take_drop (px_len px (length es)) es). apply prfn_bpins_t_slice_app; [|done|done]. intros Hs. apply Hl1. by left.
    - (* AsSliceLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[C _]". destruct Hu as [Hn Hu'].
      have Hsz : syn_sized 𝔅 by destruct k; try done; destruct Hn.
      have Hk' : uk_slice k = UESl by destruct k.
      rewrite Hk' in Hu'.
      iDestruct (IH col bk UESl false _ m with "C") as %Hc; [done|done|by apply Hr, lty_pok_rsshape|].
      iPureIntro. intros π. destruct (Hc π) as [Hl Hp]. split.
      + rewrite prfn_blen_struct syn_vbsize_struct. simpl in Hl.
        rewrite (Hl (or_introl Hsz)) length_parray_to_list syn_bsize_array. done.
      + by apply prfn_bpins_t_asslice.
    - (* UnionLty: the valid fields at their byte states *)
      iEval (cbn [ltype_obowncb]) in "H".
      iDestruct (union_cnode_cases _ _ _ (λ 𝔅 lt bk', ltype_obowncb col bk' o false false false lt m) with "H")
        as (rc rs γ fbs tπs ->) "[%Hf C]".
      destruct Hf as (Hpat & Hlen & Htp & _ & _ & _).
      destruct Hu as [_ Hu']. have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL_pure_ok _ _ (λ j, ∀ rj, rs -!! j = Some rj → ∀ π, prfn_bpins_t rj (tπs j π) π)
        with "C") as %Hc.
      { intros j _. cbn beta. destruct (ults +!! j) as [lt|] eqn:Ej; last first.
        { iIntros "_". iPureIntro. intros rj Hj. exfalso.
          have := proj1 (proj1 (upat_p_eq _ _) Hpat j) (mk_is_Some _ _ Hj). rewrite Ej. by intros [? ?]. }
        destruct (rs -!! j) as [rj|] eqn:Hj; [|by iIntros "_ %"].
        iIntros "Cj".
        have Hui : lty_pok UIn lt.
        { revert Hu'. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hs.
          have := Hs j. by rewrite Ej Hk'. }
        have Hrj := proj1 (lty_rok_union UL tyl ults p rc rs) Hr j lt rj Ej Hj.
        iDestruct (HForall_hlookup _ _ j IH lt Ej o col (γ :: bk) UIn false _ m with "Cj") as %Hd;
          [done|done|done|].
        iPureIntro. intros ? [= <-] π. apply Hd. }
      iPureIntro. intros π. destruct (Htp π) as (Hl & Hsl & _). split.
      + intros _. by rewrite Hl Hlen syn_bsize_union.
      + apply popt_all_offset_intro. intros j a Ha.
        change (nth (fin_to_nat j) (union_offsets UL 𝔅l) 0%nat) with (union_offset UL 𝔅l j).
        rewrite /tslice /bt_slice.
        change (list_slice ?o (syn_bsize ?X) ?b) with (fslice o X b).
        rewrite (Hsl j (proj1 (upat_vm rs ults j Hpat) (mk_is_Some _ _ Ha))).
        apply (proj2 (prfn_bpins_t_norm a (tπs j π) π)). by apply (Hc j (elem_of_fin_enum j)).
    - (* OpenedLty: transparent *)
      rewrite /opened_bnode. destruct p; try done. iDestruct "H" as "[_ H]".
      iApply (IHo col bk k v _ m with "H"); [done|by destruct Hu|done].
    - (* DropBlocked *)
      destruct Hr as [x ->]. iDestruct "H" as (fbs Hb Hw) "_".
      iPureIntro. intros π. rewrite Hb. split; [|apply prfn_bpins_t_in].
      apply prfn_blen_inl. intros Hs. eapply pbrel_slength; [done|]. exact (Hw π).
    - (* AsArrayLty: the array *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as ([Hk0 Hes]) "C". destruct Hu as [Hn Hu'].
      have Huk : uk_in k = UIn by destruct k; simpl in *; done. rewrite Huk in Hu'.
      have Hl : length es = ka by rewrite -Hes length_arr_split.
      iDestruct (IHa col bk UIn false _ m with "C") as %Hc; [done|done|by apply Hr|].
      iPureIntro. intros π. destruct (Hc π) as [Hlen Hp]. split.
      + intros _. rewrite Hl -syn_bsize_array. by apply (prfn_blen_sized (arr_join ka (lty_rshape lta) wa es)).
      + rewrite -Hes. by apply prfn_bpins_t_arr_split.
    - (* SumAnyLty: the sum place at the variant of the refinement *)
      iRevert "H". sumany_case r j r' IHs IHj. iIntros "H".
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & _ & C)". rewrite enum_rest_atb_eq.
      iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hu as [_ Hu']. revert Hu'. rewrite foldr_and_hcmap HForall_hlookup_iff. intros Hu'.
      have Hk' : uk_in k = UIn by destruct k.
      have Hui : lty_pok UIn (ltss +!! j) by rewrite -Hk'; apply Hu'.
      have Hrj : lty_rok (ltss +!! j) (pat_nth (pat_sum p) j) r'.
      { revert Hr. rewrite /prfn_sum /= to_xsum_pinj hmap_hlookup. done. }
      iDestruct (bi.persistent_entails_r _ _ (ltype_bown_uin_sized_pok (ltss +!! j) _ _ _ _ _ _ _ _ Hui)
        with "C") as "[C %Hsz]".
      iDestruct (IHj o col bk (uk_in k) false _ m with "C") as %Hc; [by rewrite Hk'|done|done|].
      iPureIntro. intros π. destruct (Hc π) as [Hl Hp].
      have Hl' := prfn_blen_sized _ _ Hsz Hl.
      rewrite Htπ. destruct Hrest as (Hb1 & Hb2 & _). split.
      + intros _. rewrite syn_bsize_enum /= !length_app !length_fmap Hl'. lia.
      + by apply prfn_bpins_t_sum_fill.
    - (* SliceAtLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[_ (%tπs & %Htπ & E)]". destruct Hu as [_ [HuS HuX]].
      have Hk' : uk_in k = UIn by destruct k.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π,
        (syn_sized 𝔄 → length (bt_bytes (tπ π)) = syn_bsize 𝔄) ∧ prfn_bpins_t e (tπ π) π)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L". have Hrj := Hr j e Hj. revert Hrj.
        destruct (decide _); intros Hrj.
        - iDestruct (IHX o col bk (uk_in k) false _ m with "L") as %Hc; [by rewrite Hk'|done|done|].
          iPureIntro. intros π. destruct (Hc π) as [H1 H2]. split; [|done].
          intros Hs. by apply (prfn_blen_sized e).
        - iDestruct (IHS true _ bk (uk_in k) false _ m with "L") as %Hc; [by rewrite Hk'|done|done|].
          iPureIntro. intros π. destruct (Hc π) as [H1 H2]. split; [|done].
          intros Hs. by apply (prfn_blen_sized e). }
      iPureIntro. intros π. rewrite Htπ. apply elems_pins; [done|].
      intros j e tπ' He Hb. exact (HE j e tπ' He Hb π).
  Qed.

  Lemma ltype_bown_pin_gen o {𝔄} (lt: lty 𝔄) : bown_pin_stmt o lt.
  Proof.
    intros col bk k v iv m p r tπ d g tid l Hk Hu Hr.
    exact (ltype_bown_pin_pok_gen o lt col bk k v iv m p r tπ d g tid l Hk (lty_uniq_bor_ok_pok k lt Hu) Hr).
  Qed.

  Lemma ltype_bown_pins {iv: bool} {col o 𝔄} (lt: lty 𝔄) k v m p r tπ d g tid l :
    k ≠ UNone → lty_uniq_bor_ok k lt → lty_rok lt p r →
    ltype_obowncb col [] o false v iv lt m p r tπ d g tid l ⊢ ⌜∀ π, prfn_bpins_t r (tπ π) π⌝.
  Proof.
    iIntros (Hk Hu Hr) "N". iDestruct (ltype_bown_pin_gen with "N") as %Hp; [done..|].
    iPureIntro. intros π. apply Hp.
  Qed.
End bown_pins.

(** * The lengths of the byte trees

  The bytes of the byte tree of a node have the size of the witness of its refinement
  ([syn_vbsize]), when the node is at a valid range of that size. The validity excludes the
  unsized types at positions that are not fat (their static size is not valid,
  [ptr_valid_range_sized]): the payloads of enums and unions and the elements of slice places
  are then sized; the leaves at positions that are not fat are sized by their bytes. *)
Section bown_len.
  Context `{!typeG Σ}.

  Lemma bytes_frz_sized {𝔄} (ty: type 𝔄) l x fbs : bytes_frz ty l x fbs ⊢ ⌜syn_sized 𝔄⌝.
  Proof.
    iIntros "B". destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
    iDestruct (bytes_frz_own with "B") as "B". by iDestruct (bytes_own_unsized with "B") as %[].
  Qed.

  Lemma vbytes_frz_vbsize {𝔄} (ty: type 𝔄) l x fbs : vbytes_frz ty l x fbs ⊢ ⌜length fbs = syn_vbsize x⌝.
  Proof.
    iIntros "B". iDestruct (bi.persistent_entails_r _ _ (bi.wand_entails _ _ (vbytes_frz_length _ _ _ _)) with "B") as "[B ->]".
    iApply vbytes_own_vsize. rewrite vbytes_own_frz. by iExists fbs.
  Qed.

  Lemma vbsize_wit_slice {𝔅} (es: list (prfn 𝔅)) :
    syn_vbsize (prfn_wit (𝔄:=sliceₛ 𝔅) (inr es)) = (length es * syn_bsize 𝔅)%nat.
  Proof. by rewrite /= length_fmap. Qed.

  (** A leaf at a position that is not fat is sized. *)
  Lemma leaf_bown_len {𝔄} {bk} c m (ty: type 𝔄) p r tπ d g tid l :
    bleaf (leaf_bownb bk c m ty p) r tπ d g tid l ⊢
      ⌜syn_sized 𝔄 ∧ ∀ π, length (bt_bytes (tπ π)) = syn_vbsize (prfn_wit r)⌝.
  Proof.
    iIntros "(%bπ & %Ht & H)". destruct r as [lr|]; [|done].
    iAssert ⌜syn_sized 𝔄 ∧ ∀ π, length (bπ π) = syn_bsize 𝔄⌝%I with "[H]" as %[Hs Hl].
    { rewrite /leaf_bownb.
      iAssert (∀ bk' lr', ofty_rel_bb bk' m ty lr' bπ d g tid l -∗ ⌜syn_sized 𝔄 ∧ ∀ π, length (bπ π) = syn_bsize 𝔄⌝)%I
        as "Of".
      { iIntros (bk' lr') "(%x & %fbs & _ & %Hb & B & _)". iDestruct (bkfrz_slength with "B") as %[? Hl].
        iPureIntro. split; [done|]. intros π. by rewrite Hb. }
      destruct p; try destruct c; try by iApply "Of".
      - iDestruct "H" as "(_ & [_ %Hs] & %Hl & _)". done.
      - iDestruct "H" as (x fbs) "(_ & %Hb & [[%Hs %Hl] _] & _)". iPureIntro. split; [done|].
        intros π. by rewrite Hb. }
    iPureIntro. split; [done|]. intros π. by rewrite Ht /= Hl prfn_wit_inl syn_vbsize_sized.
  Qed.

  (** A leaf at a fat position. *)
  Lemma rleaf_bown_len {𝔄} c m (ty: type 𝔄) p r tπ d g tid l :
    bleaf (rleaf_bown c m ty p) r tπ d g tid l ⊢
      ⌜∀ π, length (bt_bytes (tπ π)) = syn_vbsize (prfn_wit r)⌝.
  Proof.
    iIntros "(%bπ & %Ht & H)". destruct r as [lr|]; [|done].
    iAssert ⌜∀ π, length (bπ π) = syn_vbsize (place_rfn_wit lr)⌝%I with "[H]" as %Hl.
    { rewrite /rleaf_bown.
      iAssert (rofty_rel_b m ty lr bπ d g tid l -∗ ⌜∀ π, length (bπ π) = syn_vbsize (place_rfn_wit lr)⌝)%I
        as "Of".
      { iIntros "(%x & %fbs & _ & %Hpm & %Hb & B & _)". iDestruct (vbytes_frz_vbsize with "B") as %Hl.
        iPureIntro. intros π. by rewrite Hb Hl (syn_vbsize_pmeta x (place_rfn_wit lr)). }
      destruct p; try destruct c; try by iApply "Of".
      - by iDestruct "H" as "(_ & _ & %Hl & _)".
      - iDestruct "H" as (x fbs) "(_ & %Hpm & %Hb & [%Hl _] & _)". iPureIntro.
        intros π. by rewrite Hb Hl (syn_vbsize_pmeta x (place_rfn_wit lr)). }
    iPureIntro. intros π. by rewrite Ht /= Hl prfn_wit_inl.
  Qed.

  (** The length of the bytes of a shared compound place, from [prfn_blen]. *)
  Lemma prfn_blen_vbsize {𝔄} (r: prfn 𝔄) bs l :
    prfn_inr r → ptr_valid_range l (syn_vbsize (prfn_wit r)) → prfn_blen r bs →
    length bs = syn_vbsize (prfn_wit r).
  Proof.
    intros Hi Hv Hb. destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    { rewrite syn_vbsize_sized //. by apply prfn_blen_sized in Hb. }
    destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[lm ->]|[(L & 𝔄l & ->)|[[lm ->]|[𝔐 ->]]]]];
      (destruct r as [lr|rr]; [done|]); try done.
    rewrite vbsize_wit_slice. rewrite vbsize_wit_slice in Hv. apply Hb.
    destruct rr as [|e es]; [by right|left]. apply (ptr_valid_range_sized l).
    eapply ptr_valid_range_le; [exact Hv|]. simpl. lia.
  Qed.

  Lemma elems_tree_len (tπs: list (proph btree)) n π :
    (∀ j tπ, tπs !! j = Some tπ → length (bt_bytes (tπ π)) = n) →
    length (bt_bytes (elems_tree tπs π)) = (length tπs * n)%nat.
  Proof.
    intros H. rewrite /elems_tree /= (length_concat_const n); [by rewrite !length_fmap|].
    apply Forall_fmap, Forall_fmap, Forall_lookup=> j tπ Hj. by apply (H j).
  Qed.

  Definition bown_len_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    ∀ col bk o c v iv m p r tπ d g tid l, ptr_valid_range l (syn_vbsize (prfn_wit r)) →
      ltype_obowncb col bk o c v iv lt m p r tπ d g tid l ⊢
      ⌜∀ π, length (bt_bytes (tπ π)) = syn_vbsize (prfn_wit r)⌝.

  Lemma ltype_bown_len_gen {𝔄} (lt: lty 𝔄) : bown_len_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts _|𝔅 lt' α IHs|𝔅l EL tyl i lt' IH|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte IHe|𝔅 n lt' IH|𝔅 lt1 lt2 px IH1 IH2|𝔅 n ? ty lt' IH|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros col bk o c v iv m p r tπ d g tid l Hv; iIntros "H";
      try (destruct v; [by iApply (rleaf_bown_len with "H")|
        by iDestruct (leaf_bown_len with "H") as %[_ ?]]).
    - (* UniqLty *)
      destruct r as [lr|[[l' r'] ξi]];
        [by destruct col, c; first [iDestruct "H" as "[[]|[]]"|iDestruct "H" as "[]"]|].
      iAssert (ptr_bcellb bk l l' (prfn_pmeta r') tπ)%I with "[H]" as "B".
      { destruct col; [iDestruct "H" as "[H|H]";
          [|rewrite /uniq_col_bnodeb; by iDestruct "H" as "(_ & %tπ' & $ & _)"]|];
          destruct c; by iDestruct "H" as (tπ') "(B & _)". }
      iDestruct (ptr_bcell_len with "B") as %Hl. iPureIntro. intros π. by rewrite Hl syn_vbsize_sized // syn_bsize_uniq_bor.
    - (* OwnPtrLty *)
      destruct r as [lr|[[l' bs0] r']]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπ') "(B & _)". iDestruct (ptr_bcell_len with "B") as %Hl.
      iPureIntro. intros π. by rewrite Hl syn_vbsize_sized // syn_bsize_box.
    - (* GStructLty: the padding has the size of the value *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as (tπs bs Htπ) "[_ P]". iDestruct (struct_vpad_atb_ok with "P") as %[Hbs _].
      iPureIntro. intros π. rewrite Htπ /struct_tree /= length_fill_fields length_fmap Hbs.
      destruct u; [done|]. by rewrite syn_bsize_struct.
    - (* ShrBlocked *)
      shrblk_ccase ltac:(fun Hn => idtac).
      { destruct v; [by iApply (rleaf_bown_len with "H")|by iDestruct (leaf_bown_len with "H") as %[_ ?]]. }
      destruct c.
      + iEval (cbn [ltype_obowncb]; rewrite Hn) in "H". iDestruct "H" as "[_ H]".
        by iApply (IHs with "H").
      + iDestruct (ltype_bown_shrblk_facts with "H") as "([_ [Hi _]] & _ & %Hlp & _)"; [done|].
        iDestruct "Hi" as %Hi. iPureIntro. intros π. eapply prfn_blen_vbsize; [done|exact Hv|].
        apply Hlp.
    - (* SumLty: the payload is sized *)
      destruct r as [lr|s]; [by iDestruct "H" as "[]"|].
      iEval (cbn [ltype_obowncb]; rewrite /sum_bnodeb) in "H".
      destruct (psum_proj i s) as [r'|] eqn:Hs; last first.
      { iDestruct "H" as "[]". }
      iDestruct "H" as (b1 b2 tπ' Htπ) "[R C]". rewrite enum_rest_atb_eq. iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hrest as (Hb1 & Hb2 & _). rewrite syn_vbsize_enum syn_bsize_enum in Hv.
      have Hvp : ptr_valid_range (l +ₗ enum_offset EL 𝔅l i) (syn_bsize (𝔅l !!ₗ i)).
      { apply (ptr_valid_range_shift _ _ _ _ Hv). lia. }
      have Hsz := ptr_valid_range_sized _ _ Hvp.
      iDestruct (IH with "C") as %Hc; [by rewrite syn_vbsize_sized|].
      iPureIntro. intros π. rewrite Htπ syn_vbsize_enum syn_bsize_enum /= !length_app !length_fmap Hc.
      rewrite syn_vbsize_sized //.
      lia.
    - (* ShrLty *)
      iDestruct "H" as "[H _]". by iDestruct (leaf_bown_len with "H") as %[_ ?].
    - (* OfRes *)
      destruct r as [lr|]; [|done]. iDestruct "H" as (x fbs) "(_ & %Hb & B & _)".
      iDestruct (bkfrz_slength with "B") as %[Hs Hl]. iPureIntro. intros π.
      by rewrite Hb /= Hl prfn_wit_inl syn_vbsize_sized.
    - (* ResUniqLty *)
      destruct r as [lr|[[l' r'] ξi]]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "(B & _)". iDestruct (ptr_bcell_len with "B") as %Hl.
      iPureIntro. intros π. by rewrite Hl syn_vbsize_sized // syn_bsize_uniq_bor.
    - (* Moved *)
      destruct r as [lr|]; [|done]. iDestruct "H" as (bs fbs Hb Hw) "(_ & _ & %Hs & _)".
      iPureIntro. intros π. rewrite Hb /= prfn_wit_inl syn_vbsize_sized //.
      eapply pbrel_slength; [done|]. exact (Hw π).
    - (* SliceLty: the elements are at valid ranges of their static size *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|]. change (list (prfn 𝔅)) in es.
      iDestruct "H" as (tπs Htπ) "E". rewrite vbsize_wit_slice in Hv.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔅)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L".
        have Hj' := lookup_lt_Some _ _ _ Hj.
        have Hve : ptr_valid_range (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_bsize 𝔅).
        { apply (ptr_valid_range_shift _ _ _ _ Hv). nia. }
        have Hsz := ptr_valid_range_sized _ _ Hve.
        iDestruct (IHe with "L") as %Hc; [by rewrite syn_vbsize_sized|].
        iPureIntro. intros π. by rewrite Hc syn_vbsize_sized. }
      iPureIntro. intros π. rewrite vbsize_wit_slice Htπ Hl. apply elems_tree_len.
      intros j tπ' Hj. destruct (lookup_lt_is_Some_2 es j) as [e He]; [apply lookup_lt_Some in Hj; lia|].
      exact (HE j e tπ' He Hj π).
    - (* ArrayLty: the elements are at valid ranges of their static size *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|]. change (list (prfn 𝔅)) in es.
      iDestruct "H" as (Hlen tπs Htπ) "E". rewrite vbsize_wit_slice in Hv.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔅)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L".
        have Hj' := lookup_lt_Some _ _ _ Hj.
        have Hve : ptr_valid_range (l +ₗ (j * syn_bsize 𝔅)%nat) (syn_bsize 𝔅).
        { apply (ptr_valid_range_shift _ _ _ _ Hv). nia. }
        have Hsz := ptr_valid_range_sized _ _ Hve.
        iDestruct (IH with "L") as %Hc; [by rewrite syn_vbsize_sized|].
        iPureIntro. intros π. by rewrite Hc syn_vbsize_sized. }
      iPureIntro. intros π. rewrite vbsize_wit_slice Htπ Hl. apply elems_tree_len.
      intros j tπ' Hj. destruct (lookup_lt_is_Some_2 es j) as [e He]; [apply lookup_lt_Some in Hj; lia|].
      exact (HE j e tπ' He Hj π).
    - (* ConcatLty *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|]. change (list (prfn 𝔅)) in es.
      iDestruct "H" as ([_ Hpx] tπ1 tπ2 Htπ) "[C1 C2]". rewrite vbsize_wit_slice in Hv.
      have Hk : px_len px (length es) ≤ length es := Hpx.
      iDestruct (IH1 with "C1") as %H1.
      { rewrite prfn_wit_slice_join vbsize_wit_slice length_take. eapply ptr_valid_range_le; [exact Hv|]. len_unify; nia. }
      iDestruct (IH2 with "C2") as %H2.
      { rewrite prfn_wit_slice_join vbsize_wit_slice length_drop. apply (ptr_valid_range_shift _ _ _ _ Hv).
        rewrite -Nat.mul_add_distr_r. apply Nat.mul_le_mono_r. len_unify; lia. }
      iPureIntro. intros π. rewrite Htπ /= length_app H1 H2 !prfn_wit_slice_join !vbsize_wit_slice length_take length_drop.
      len_unify. rewrite Nat.min_l; [|lia]. rewrite -Nat.mul_add_distr_r. f_equal. rewrite ?length_fmap. lia.
    - (* AsSliceLty *)
      destruct r as [lr|rs]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as "[C _]". rewrite syn_vbsize_struct syn_bsize_array in Hv.
      iDestruct (IH with "C") as %Hc.
      { by rewrite vbsize_wit_slice length_parray_to_list. }
      iPureIntro. intros π. rewrite Hc vbsize_wit_slice length_parray_to_list syn_vbsize_struct.
      by rewrite syn_bsize_array.
    - (* UnionLty: the tree has the bytes of the union *)
      iEval (cbn [ltype_obowncb]) in "H".
      iDestruct (union_cnode_cases _ _ _ (λ 𝔅 lt bk', ltype_obowncb col bk' o c false false lt m) with "H")
        as (rc rs γ fbs tπs ->) "[%Hf _]".
      destruct Hf as (_ & Hlen & Htp & _). iPureIntro. intros π. destruct (Htp π) as [Hl _].
      by rewrite syn_vbsize_union syn_bsize_union Hl Hlen.
    - (* OpenedLty: transparent *)
      destruct c.
      + iDestruct "H" as "[_ H]". by iApply (IHo with "H").
      + rewrite /opened_bnode. destruct p; try done. iDestruct "H" as "[_ H]".
        by iApply (IHo with "H").
    - (* DropBlocked *)
      destruct r as [lr|]; [|done]. iDestruct "H" as (fbs Hb Hw) "(_ & _ & %Hs)".
      iPureIntro. intros π. rewrite Hb /= prfn_wit_inl syn_vbsize_sized //.
      eapply pbrel_slength; [done|]. exact (Hw π).
    - (* AsArrayLty: the array *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|].
      iDestruct "H" as ([Hk0 Hes]) "C". have Hl : length es = ka by rewrite -Hes length_arr_split.
      have Ha : ∀ x: ~~(arrayₛ ka Aa), syn_vbsize x = syn_bsize (arrayₛ ka Aa) by done.
      rewrite vbsize_wit_slice in Hv.
      iDestruct (IHa with "C") as %Hc; [by rewrite Ha syn_bsize_array -Hl|].
      iPureIntro. intros π. by rewrite Hc vbsize_wit_slice Ha syn_bsize_array Hl.
    - (* SumAnyLty: the payload of the variant is sized *)
      iRevert "H". sumany_case r j r' IHs IHj. iIntros "H".
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & _ & C)". rewrite enum_rest_atb_eq. iDestruct "R" as "(_ & _ & %Hrest & _)".
      destruct Hrest as (Hb1 & Hb2 & _). rewrite syn_vbsize_enum syn_bsize_enum in Hv.
      have Hvp : ptr_valid_range (l +ₗ enum_offset ELs 𝔄s j) (syn_bsize (𝔄s !!ₗ j)).
      { apply (ptr_valid_range_shift _ _ _ _ Hv). lia. }
      have Hsz := ptr_valid_range_sized _ _ Hvp.
      iDestruct (IHj with "C") as %Hc; [by rewrite syn_vbsize_sized|].
      iPureIntro. intros π. rewrite Htπ syn_vbsize_enum syn_bsize_enum /= !length_app !length_fmap Hc.
      rewrite syn_vbsize_sized //.
      lia.
    - (* MaybeMoved *) rewrite ltype_obownb_maybe_moved; mm_ihcase IHMo IHMm.
    - (* SliceAtLty: the elements are at valid ranges of their static size *)
      destruct r as [lr|es]; [by iDestruct "H" as "[]"|]. change (list (prfn 𝔄)) in es.
      iDestruct "H" as "[_ (%tπs & %Htπ & E)]". rewrite vbsize_wit_slice in Hv.
      iDestruct (big_sepL2_pure_lookup _ (λ j e tπ, ∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄)
        with "E") as %[Hl HE].
      { intros j e tπ' Hj _. iIntros "L".
        have Hj' := lookup_lt_Some _ _ _ Hj.
        have Hve : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hv). nia. }
        have Hsz := ptr_valid_range_sized _ _ Hve.
        destruct (decide _).
        - iDestruct (IHX with "L") as %Hc; [by rewrite syn_vbsize_sized|].
          iPureIntro. intros π. by rewrite Hc syn_vbsize_sized.
        - iDestruct (IHS with "L") as %Hc; [by rewrite syn_vbsize_sized|].
          iPureIntro. intros π. by rewrite Hc syn_vbsize_sized. }
      iPureIntro. intros π. rewrite vbsize_wit_slice Htπ Hl. apply elems_tree_len.
      intros j tπ' Hj. destruct (lookup_lt_is_Some_2 es j) as [e He]; [apply lookup_lt_Some in Hj; lia|].
      exact (HE j e tπ' He Hj π).
  Qed.

  Lemma ltype_bown_len {iv: bool} {col o 𝔄} {bk} c v (lt: lty 𝔄) m p r tπ d g tid l :
    ptr_valid_range l (syn_vbsize (prfn_wit r)) →
    ltype_obowncb col bk o c v iv lt m p r tπ d g tid l ⊢
      ⌜∀ π, length (bt_bytes (tπ π)) = syn_vbsize (prfn_wit r)⌝.
  Proof. apply ltype_bown_len_gen. Qed.
End bown_len.
