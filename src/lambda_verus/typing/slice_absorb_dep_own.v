(** * The absorb of a column of leaves of any type, in [Owned] mode

The absorb of [slice_absorb_dep.v] for a slice place that is not the whole referent of a unique
borrow (the pointee of a box, [pctx_ltail]): the other elements get blocked leaves refined by
fresh variables, resolved at once to the current values of the leaves and reserved by the
enclosing unique borrows, if any. The leaves of the column become prophetic leaves, so the byte
tree of the slice place changes: each leaf of the column becomes the leaf of its byte prophecy,
which is the overlay of the old tree with the new masks ([hole_cond]). Outside the column the
trees keep their bytes, which agree with their masks ([lty_rfn_pinned], from the pins of the
nodes, [ltype_bown_pin_pok_gen]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From guarding Require Import guard tactics.
From lrust.typing Require Export slice_absorb_dep.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own value_ctx bmask_plug pctx_tree
  pctx_retype uniq_cmra bown_obs bytes_layout.
Set Default Proof Using "Type".

Section absorb_dep_own.
  Context `{!typeG Σ}.

  (** ** The bytes of a tree agree with its mask *)

  (** At the positions where the mask [mk] has a byte prophecy, the bytes [bs] are its bytes. *)
  Definition bpinned (mk: list (option fbyte)) (bs: list fbyte) : Prop :=
    ∀ p b, mk !! p = Some (Some b) → p < length bs → bs !! p = Some b.

  Lemma bpinned_bover mk bs : bpinned mk bs → bover mk bs = bs.
  Proof.
    intros H. apply list_eq=> p. rewrite lookup_bover.
    destruct (bs !! p) as [b0|] eqn:Hb; [|done]. simpl.
    destruct (mk !! p) as [[b|]|] eqn:Hm; simpl; [|done|done].
    have Hp : p < length bs by eapply lookup_lt_Some.
    rewrite (H p b Hm Hp) in Hb. by injection Hb as ->.
  Qed.

  Lemma place_rfn_bmask_pinned {𝔄} (lr: place_rfn 𝔄) n π bs :
    place_rfn_bpin_at lr bs π → bpinned (place_rfn_bmask lr n π) bs.
  Proof.
    destruct lr as [x|x₀ f fb]; simpl.
    - intros _ p b Hp. by apply lookup_replicate in Hp as [? _].
    - intros -> p b Hp Hl. rewrite list_lookup_fmap in Hp.
      apply fmap_Some in Hp as (b' & Hb' & [= ->]).
      have Hpn : p < n by apply lookup_lt_Some in Hb'; rewrite length_fit in Hb'.
      rewrite /fit lookup_app_l in Hb'; [|rewrite length_take; lia].
      rewrite lookup_take in Hb'; [done|lia].
  Qed.

  (** A child at offset [o] of [sz] bytes, pinned at the slice of the bytes. *)
  Lemma bpinned_slice_at (m: list (option fbyte)) (bs: list fbyte) o sz p b :
    length m = sz → bpinned m (list_slice o sz bs) → o ≤ p < o + sz → m !! (p - o) = Some (Some b) →
    p < length bs → bs !! p = Some b.
  Proof.
    intros Hm H Hp Hb Hl.
    have Hs : p - o < length (list_slice o sz bs) by rewrite /list_slice length_take length_drop; lia.
    have := H (p - o) b Hb Hs. rewrite lookup_list_slice decide_True; [|lia].
    by replace (o + (p - o)) with p by lia.
  Qed.

  Lemma bmask_merge_lookup o mk acc p b :
    bmask_merge o mk acc !! p = Some (Some b) →
    (o ≤ p ∧ mk !! (p - o) = Some (Some b)) ∨ acc !! p = Some (Some b).
  Proof.
    rewrite /bmask_merge list_lookup_imap. destruct (acc !! p) as [a|] eqn:Ha; [|done]. simpl.
    case_decide; [|intros [= ->]; by right].
    destruct (mk !! (p - o)) as [[b'|]|] eqn:Hm; simpl; intros [= ->]; [left; by split|by right|by right].
  Qed.

  Lemma forallb_hcmap_hlookup {F: syn_type → Type} (f: ∀ X, F X → bool) {Xl} (xl: hlist F Xl) i :
    forallb id (hcmap f xl) = true → f _ (xl +!! i) = true.
  Proof.
    revert i. induction xl as [|X Xl x xl IH]; intros i; inv_fin i; [|intros j]; simpl;
      intros H; apply andb_true_iff in H as [H1 H2]; [done|by apply IH].
  Qed.

  (** The refinement of an element place of a uniform slice place has no structured nodes that
      are not pinned: the bytes of a node agree with its masks. *)
  Definition lty_pinned_stmt {𝔄} (lt: lty 𝔄) : Prop :=
    lty_colok false lt = true → ∀ y ζm q t π, prfn_bpins_t (lty_rfn lt y ζm q) t π →
      ∀ n, bpinned (prfn_bmask (lty_rfn lt y ζm q) n π) (bt_bytes t).

  Lemma fields_pinned {𝔄l} (lts: hlist lty 𝔄l) ζm q t π :
    HForall (λ _ lt, lty_pinned_stmt lt) lts →
    forallb id (hcmap (λ _ lt, lty_colok false lt) lts) = true →
    ∀ j y offs p b,
      pall_offset (λ X o (r': prfn X), prfn_bpins_t r' (tslice o X t) π) offs (fields_rfn ζm q lts j y) →
      ff_at (zip offs (plist_to_list (pmap (G:=λ _, list (option fbyte))
        (λ X r', prfn_bmask (𝔄:=X) r' (fslot false r') π) (fields_rfn ζm q lts j y)))) p = Some (Some b) →
      p < length (bt_bytes t) → bt_bytes t !! p = Some b.
  Proof.
    induction 1 as [|𝔅 𝔅l lt lts Hlt _ IH]; intros Hc j y offs p b Hpin Hff Hl.
    { destruct offs; simpl in Hff; done. }
    simpl in Hc. apply andb_true_iff in Hc as [Hc1 Hc2].
    destruct offs as [|o offs]; [done|]. destruct Hpin as [Hp0 Hps].
    cbn [fields_rfn pmap plist_to_list zip zip_with ff_at fst snd] in Hff.
    case_decide as Hin.
    - apply (bpinned_slice_at (prfn_bmask (lty_rfn lt (phd y) ζm (fcode j ++ q)) (syn_bsize 𝔅) π) _
        o (syn_bsize 𝔅)); [apply length_prfn_bmask| | |done|done].
      + exact (Hlt Hc1 (phd y) ζm (fcode j ++ q) (tslice o 𝔅 t) π Hp0 _).
      + rewrite /fslot length_prfn_bmask in Hin. lia.
    - exact (IH Hc2 (S j) (ptl y) offs p b Hps Hff Hl).
  Qed.

  Lemma urfn_pinned {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) ζm q t π :
    HForall (λ _ ol, ∀ lt, ol = Some lt → lty_pinned_stmt lt) lts →
    forallb id (hcmap (λ _ ol, match ol with Some lt => lty_colok false lt | None => true end) lts) = true →
    ∀ j xs offs acc p b,
      popt_all_offset (λ X o (r': prfn X), prfn_bpins_t r' (tslice o X t) π) offs
        (urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
          ζm q j xs) →
      popt_fold_offset (λ X o (r': prfn X) acc, bmask_merge o (prfn_bmask r' (syn_bsize X) π) acc) offs
        (urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
          ζm q j xs) acc !! p = Some (Some b) →
      p < length (bt_bytes t) → (acc !! p = Some (Some b) → bt_bytes t !! p = Some b) →
      bt_bytes t !! p = Some b.
  Proof.
    induction 1 as [|𝔅 𝔅l ol lts Hol _ IH]; intros Hc j xs offs acc p b Hpin Hm Hl Hacc; [by apply Hacc|].
    simpl in Hc. apply andb_true_iff in Hc as [Hc1 Hc2].
    destruct xs as [ox xs]. cbn [hmap urfn_entries popt_all_offset popt_fold_offset phd ptl] in Hpin, Hm.
    destruct Hpin as [Hp0 Hps].
    have Hrest : popt_fold_offset (λ X o (r': prfn X) acc, bmask_merge o (prfn_bmask r' (syn_bsize X) π) acc)
      (tail offs) (urfn_entries (hmap (λ _ ol, match ol with Some lt => Some (lty_rfn lt) | None => None end) lts)
        ζm q (S j) xs) acc !! p = Some (Some b) → bt_bytes t !! p = Some b.
    { intros H. exact (IH Hc2 (S j) xs (tail offs) acc p b Hps H Hl Hacc). }
    destruct ol as [lt|], ox as [y|]; simpl in Hm, Hp0; try by apply Hrest.
    apply bmask_merge_lookup in Hm as [[Ho Hm]|Hm]; [|by apply Hrest].
    have Hlt : p - default 0 (head offs) < syn_bsize 𝔅.
    { apply lookup_lt_Some in Hm. by rewrite length_prfn_bmask in Hm. }
    apply (bpinned_slice_at (prfn_bmask (lty_rfn lt y ζm (fcode j ++ q)) (syn_bsize 𝔅) π) _
      (default 0 (head offs)) (syn_bsize 𝔅)); [apply length_prfn_bmask| |lia|done|done].
    exact (Hol lt eq_refl Hc1 y ζm (fcode j ++ q) _ π Hp0 _).
  Qed.

  Lemma lty_rfn_pinned {𝔄} (lt: lty 𝔄) : lty_pinned_stmt lt.
  Proof.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 lt' κ' IH|𝔅l EL tyl i lt' _|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte _|𝔅 n lt' _|𝔅 lt1 lt2 px _ _|𝔅 n ? ty lt' _|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo _|𝔄 tyd αd|Aa ka Hka tya wa lta _|𝔄s ELs ltss IHs|𝔄 φM tyM _ _|𝔄 ltS pxS ltX _ _] using lty_ind';
      intros Hc y ζm q t π Hp nm; simpl in Hc; try done;
      try (rewrite prfn_bpins_t_inl in Hp; rewrite prfn_bmask_inl; by apply place_rfn_bmask_pinned).
    - (* UniqLty *) intros p b Hb. by apply lookup_replicate in Hb as [? _].
    - (* OwnPtrLty *) intros p b Hb. by apply lookup_replicate in Hb as [? _].
    - (* GStructLty *)
      apply andb_true_iff in Hc as [Hu Hc]. destruct u; [done|].
      rewrite lty_rfn_struct in Hp |- *. intros p b Hb Hl.
      cbn [prfn_bmask] in Hb. rewrite fill_fields_lookup in Hb.
      case_decide; [|done]. destruct (ff_at _ p) as [v|] eqn:Hff; last first.
      { by apply lookup_replicate in Hb as [? _]. }
      injection Hb as ->. cbn [prfn_bpins_t] in Hp.
      exact (fields_pinned lts ζm q t π IH Hc 0 y _ p b Hp Hff Hl).
    - (* ShrBlocked *) by apply IH.
    - (* ResUniqLty *) intros p b Hb. by apply lookup_replicate in Hb as [? _].
    - (* UnionLty *)
      cbn [lty_rfn] in Hp |- *. case_decide; last first.
      { rewrite /prfn_dummy prfn_bpins_t_inl in Hp. rewrite /prfn_dummy prfn_bmask_inl.
        by apply place_rfn_bmask_pinned. }
      intros p b Hb Hl. cbn [prfn_bmask snd] in Hb. cbn [prfn_bpins_t snd] in Hp.
      apply (urfn_pinned ults ζm q t π IH Hc 0 y.2 _ _ p b Hp Hb Hl).
      intros Hr. by apply lookup_replicate in Hr as [? _].
    - (* SumAnyLty *)
      apply andb_true_iff in Hc as [Hc _]. cbn [lty_rfn] in Hp |- *.
      destruct (to_xsum y) as [j z]. rewrite hmap_hlookup in Hp |- *.
      have IHj := HForall_hlookup _ _ j IHs. cbv beta in IHj.
      have Hcj := forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) ltss j Hc. cbv beta in Hcj.
      intros p b Hb Hl. rewrite prfn_bmask_sum lookup_inserts_gen in Hb.
      rewrite /prfn_sum /= psum_all_offset_pinj enum_offsets_nth in Hp.
      case_decide as Hin; last first.
      { by apply lookup_replicate in Hb as [? _]. }
      case_decide; [|done].
      apply (bpinned_slice_at (prfn_bmask (lty_rfn (ltss +!! j) z ζm (false :: q)) (syn_bsize (𝔄s !!ₗ j)) π) _
        (enum_offset ELs 𝔄s j) (syn_bsize (𝔄s !!ₗ j)));
        [apply length_prfn_bmask| |rewrite length_prfn_bmask in Hin; lia|done|done].
      exact (IHj Hcj z ζm (false :: q) _ π Hp _).
  Qed.

  (** ** The positions of the pins of the elements *)

  Lemma lty_colok_pok {𝔄} (lt: lty 𝔄) : lty_colok false lt = true → lty_pok UIn lt.
  Proof.
    induction 𝔄, lt as [𝔅 ty|𝔅 ty α|𝔅 lt' κ' _|𝔅 n lt' _|𝔄l L u lts IH|𝔅 lt' κ' IH|𝔅l EL tyl i lt' _|
      𝔅 lt' κ' _|𝔅 ty|𝔅 lt' κ' _|𝔅 ty|𝔅 lte _|𝔅 n lt' _|𝔅 lt1 lt2 px _ _|𝔅 n ? ty lt' _|
      𝔅l UL tyl ults IH|𝔄 lto tyo κo κlo _|𝔄 tyd αd|Aa ka Hka tya wa lta _|𝔄s ELs ltss IHs|𝔄 φM tyM _ _|𝔄 ltS pxS ltX _ _] using lty_ind';
      intros Hc; simpl in Hc; try done.
    - (* GStructLty *)
      apply andb_true_iff in Hc as [Hu Hc]. destruct u; [done|]. apply lty_pok_struct.
      split; [done|]. clear Hu. induction IH as [|𝔅 𝔅l lt lts Hlt _ IHl]; [done|].
      simpl in Hc. apply andb_true_iff in Hc as [Hc1 Hc2]. split; [by apply Hlt|by apply IHl].
    - (* ShrBlocked *) split; [done|]. destruct (lty_ushapeb lt'); by apply IH.
    - (* UnionLty *)
      split; [done|]. simpl. rewrite foldr_and_hcmap HForall_hlookup_iff. intros j.
      have Hj := forallb_hcmap_hlookup _ ults j Hc. have IHj := HForall_hlookup _ _ j IH.
      cbv beta in Hj, IHj. destruct (ults +!! j) as [lt|]; [by apply IHj|done].
    - (* SumAnyLty *)
      apply andb_true_iff in Hc as [Hc _]. split; [done|]. simpl.
      rewrite foldr_and_hcmap HForall_hlookup_iff. intros j.
      apply (HForall_hlookup _ _ j IHs). exact (forallb_hcmap_hlookup (λ _ lt, lty_colok false lt) ltss j Hc).
  Qed.

  (** ** Field contexts *)

  Lemma pctx_fields_hfat {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → pctx_hfat Ke false = false.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. rewrite andb_false_r. by apply IH.
  Qed.

  Lemma pctx_fields_mode {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) m : pctx_fields Ke → pctx_mode Ke m = m.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_depth {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) d : pctx_fields Ke → pctx_depth Ke d = d.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_hinv {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) iv : pctx_fields Ke → pctx_hinv Ke iv = iv.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_region {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → pctx_in_region Ke = true.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_rmk {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) mk : pctx_fields Ke → pctx_rmk Ke mk = mk.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_uexcl {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → PctxUExcl Ke.
  Proof.
    rewrite /PctxUExcl. intros HK.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_noref {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → PctxNoRef Ke.
  Proof.
    rewrite /PctxNoRef. intros HK.
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_swf_c {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) : pctx_fields Ke → PctxSwf Ke.
  Proof.
    intros HK. split; [by apply pctx_fields_swf|].
    induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH];
      simpl in HK |- *; try done.
    apply andb_True in HK as [Hu HK]. destruct u; [done|]. split; [done|]. by apply IH.
  Qed.

  Lemma pctx_fields_in {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x : pctx_fields Ke → pctx_in Ke x.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, HK |- *; simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  Lemma pctx_fields_umsep {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) x ζm q : pctx_fields Ke → pctx_umsep Ke x ζm q.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, q, HK |- *; simpl in HK |- *; try done.
    apply andb_True in HK as [_ HK]. by apply IH.
  Qed.

  (** The frame of a field context keeps the backend and does not see the exclusive bytes of the
      hole. *)
  Lemma pctx_fields_frame_bk {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk o v iv n pm m x ζm q r tπh Xh bkh tπ d g tid l :
    pctx_fields Ke →
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜bkh = bk⌝.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in v, x, q, tπ, l, r, tπh, HK |- *; simpl in HK; try done.
    - iIntros "[_ $]".
    - apply andb_True in HK as [_ HK]. iIntros "(% & % & % & % & _ & _ & _ & K & _)". by iApply IH.
  Qed.

  Lemma pctx_fields_frame_xh {𝔅 𝔄} (Ke: pctx 𝔅 𝔄) bk o v iv n pm m x ζm q r tπh Xh Xh' bkh tπ d g tid l :
    pctx_fields Ke →
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    pctx_obgownb bk o v iv Ke n pm m x ζm q r tπh Xh' bkh tπ d g tid l.
  Proof.
    intros HK. induction Ke as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | | | |𝔅 𝔄s ltS0 pxS wS K IH]
      in v, x, q, tπ, l, r, tπh, HK |- *; simpl in HK; try done.
    apply andb_True in HK as [_ HK].
    iIntros "(%tπsb & %tπk & %tπsa & %bs & H1 & H2 & Fb & K & Fa & P)".
    iExists tπsb, tπk, tπsa, bs. iFrame "H1 H2 Fb Fa P". by iApply IH.
  Qed.
  (** ** The change of the trees *)

  (** The change of the byte tree of a region (bytes [B], mask [M], marks [K]) to a new one, as
      [hole_cond] (with the recorded bytes kept) asks: the new bytes are the old ones overlaid with
      the new mask, the new mask has a byte prophecy wherever the old one has, and the new marks
      are old marks. *)
  Definition brel (M M': list (option fbyte)) (B B': list fbyte) (K K': list (option fbyte)) : Prop :=
    B' = bover M' B ∧ bmask_incl M M' ∧ rmarks_keep M K K' B.

  Lemma brel_self M B K : bpinned M B → brel M M B B K K.
  Proof.
    intros H. split; [by rewrite bpinned_bover|]. split; [apply bmask_incl_refl|apply rmarks_keep_refl].
  Qed.

  Lemma brel_inserts o (L: list fbyte) M B K :
    bpinned M B → length M = length B → o + length L ≤ length B →
    brel M (list_inserts o (Some <$> L) M) B (list_inserts o L B) K
      (list_inserts o (replicate (length L) None) K).
  Proof.
    intros Hp HM Ho. split_and!.
    - apply list_eq=> p. rewrite lookup_bover !lookup_inserts_gen length_fmap HM.
      destruct (decide (o ≤ p < o + length L)) as [Hin|Hin].
      + destruct (decide (p < length B)) as [Hb|Hb].
        * have [b Hb'] : is_Some (L !! (p - o)) by apply lookup_lt_is_Some_2; lia.
          have [b0 Hb0] : is_Some (B !! p) by apply lookup_lt_is_Some_2.
          by rewrite Hb' list_lookup_fmap Hb' Hb0.
        * by rewrite (lookup_ge_None_2 B p); [|lia].
      + destruct (B !! p) as [b0|] eqn:E; [|done]. simpl.
        destruct (M !! p) as [[b|]|] eqn:Hm; simpl; [|done|done].
        have Hb := Hp p b Hm (lookup_lt_Some _ _ _ E). rewrite E in Hb. by injection Hb as ->.
    - intros p b Hm. rewrite lookup_inserts_gen length_fmap. case_decide as Hin; [case_decide|].
      + have [b' Hb'] : is_Some (L !! (p - o)) by apply lookup_lt_is_Some_2; lia.
        exists b'. by rewrite list_lookup_fmap Hb'.
      + exfalso. apply lookup_lt_Some in Hm. lia.
      + by exists b.
    - intros p b. rewrite lookup_inserts_gen length_replicate. case_decide as Hin; [case_decide|].
      + rewrite lookup_replicate. intros [? _]. done.
      + done.
      + intros H. by left.
  Qed.

  Lemma bover_app M1 M2 B1 B2 :
    length M1 = length B1 → bover (M1 ++ M2) (B1 ++ B2) = bover M1 B1 ++ bover M2 B2.
  Proof.
    intros Hl. apply list_eq=> p. rewrite lookup_bover.
    destruct (decide (p < length B1)).
    - rewrite !lookup_app_l ?length_bover //; [|lia]. by rewrite lookup_bover.
    - rewrite !lookup_app_r ?length_bover; [|lia..]. rewrite lookup_bover. by rewrite Hl.
  Qed.

  Lemma brel_app M1 M1' B1 B1' K1 K1' M2 M2' B2 B2' K2 K2' :
    length M1 = length B1 → length M1' = length B1 → length K1 = length B1 → length K1' = length B1 →
    brel M1 M1' B1 B1' K1 K1' → brel M2 M2' B2 B2' K2 K2' →
    brel (M1 ++ M2) (M1' ++ M2') (B1 ++ B2) (B1' ++ B2') (K1 ++ K2) (K1' ++ K2').
  Proof.
    intros HM HM' HK HK' (Hb1 & Hi1 & Hr1) (Hb2 & Hi2 & Hr2). split_and!.
    - by rewrite bover_app // Hb1 Hb2.
    - intros p b. destruct (decide (p < length M1)).
      + rewrite lookup_app_l // => Hm. destruct (Hi1 p b Hm) as [b' Hb'].
        exists b'. rewrite lookup_app_l //. lia.
      + rewrite lookup_app_r; [|lia]. intros Hm. destruct (Hi2 _ b Hm) as [b' Hb'].
        exists b'. rewrite lookup_app_r; [|lia]. by rewrite HM' -HM.
    - intros p b. destruct (decide (p < length K1')).
      + rewrite lookup_app_l // => Hk. destruct (Hr1 p b Hk) as [H|[H1 H2]].
        * left. rewrite lookup_app_l //. lia.
        * right. rewrite !lookup_app_l //; lia.
      + rewrite lookup_app_r; [|lia]. intros Hk. destruct (Hr2 _ b Hk) as [H|[H1 H2]].
        * left. rewrite lookup_app_r; [|lia]. by rewrite HK -HK'.
        * right. rewrite !lookup_app_r; [|lia..]. rewrite HM -HK'. by split.
  Qed.

  Lemma brel_concat (Ms Ms' Ks Ks': list (list (option fbyte))) (Bs Bs': list (list fbyte)) sz :
    length Ms = length Bs → length Ms' = length Bs → length Ks = length Bs → length Ks' = length Bs →
    length Bs' = length Bs →
    (∀ j B, Bs !! j = Some B →
      length (Ms !!! j) = sz ∧ length (Ms' !!! j) = sz ∧ length B = sz ∧ length (Ks !!! j) = sz ∧
      length (Ks' !!! j) = sz ∧ brel (Ms !!! j) (Ms' !!! j) B (Bs' !!! j) (Ks !!! j) (Ks' !!! j)) →
    brel (concat Ms) (concat Ms') (concat Bs) (concat Bs') (concat Ks) (concat Ks').
  Proof.
    revert Ms Ms' Ks Ks' Bs'. induction Bs as [|B Bs IH]; intros Ms Ms' Ks Ks' Bs' H1 H2 H3 H4 H5 H.
    { destruct Ms, Ms', Ks, Ks', Bs'; simpl in *; try lia. split; [done|].
      split; intros j b0 Hj; exfalso; apply lookup_lt_Some in Hj; simpl in Hj; lia. }
    destruct Ms as [|M Ms], Ms' as [|M' Ms'], Ks as [|K Ks], Ks' as [|K' Ks'], Bs' as [|B' Bs'];
      simpl in *; try lia.
    destruct (H 0 B eq_refl) as (H1' & H2' & H3' & H4' & H5' & Hb). cbn in H1', H2', H3', H4', H5', Hb.
    apply brel_app; [lia|lia|lia|lia|exact Hb|]. apply IH; [lia..|]. intros j B0 Hj. exact (H (S j) B0 Hj).
  Qed.

  (** ** One element of the column *)

  (** The element [j ≠ k]: its leaf at the borrowed position [Ke] gives its ghost ownership and
      becomes, once a variable is resolved to its value, a blocked leaf from which nothing was
      lent; the byte tree of the element changes at the leaf only, to its byte prophecy. *)
  Lemma elem_absorb_dep_own {iv: bool} {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α m
      y ζm q ξ tπ d g tid l :
    pctx_fields Ke → ptr_valid_range l (syn_bsize 𝔄) →
    ltype_obownb [] true false false iv (pctx_plug Ke (OfTy ty)) m (pctx_pat Ke (lty_pat (OfTy ty)))
      (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) tπ d g tid l -∗
    ∃ fbs tπ', ⌜∀ π, bt_bytes (tπ' π) =
        list_inserts (pctx_hole_offset Ke y) (PlaceGhostB (pctx_get Ke y) ξ π) (bt_bytes (tπ π)) ∧
      bt_marks (tπ' π) =
        list_inserts (pctx_hole_offset Ke y) (replicate (syn_bsize 𝔇) None) (bt_marks (tπ π))⌝ ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid ∗
      (⧖((m + S d) `max` g) -∗
        ⟨π, π (uniq_prvar (pctx_get Ke y) ξ) = phantom_cell (pctx_get Ke y) fbs π⟩ -∗
        ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (pctx_pat Ke (lty_pat (UniqBlocked ty α)))
          (pctx_rfn Ke y ζm q (inl (PlaceGhost (pctx_get Ke y) ξ))) tπ' d g tid l).
  Proof.
    intros HK Hl. have ? := pctx_fields_noref Ke HK. have ? := pctx_fields_swf_c Ke HK.
    set x := pctx_get Ke y. iIntros "N".
    have Hsh : prfn_lshape (OfTy ty) (inl (PlaceIn x)) by solve_lshape.
    have Hpmx : prfn_pmeta (inl (PlaceIn x)) = syn_pmeta (pctx_get Ke y) by exact (prfn_pmeta_inl (PlaceIn x)).
    have Hly : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    iDestruct (ltype_obown_gplug_open Ke [] false (OfTy ty) m (lty_pat (OfTy ty)) (inl (PlaceIn x))
      y ζm q tπ d g tid l Hsh Hpmx Hly with "N") as (tπh bkh) "(H & Fr & %Hlh)".
    have Hpm' : prfn_pmeta (inl (PlaceGhost x ξ)) = prfn_pmeta (inl (PlaceIn x)).
    { etrans; [apply (prfn_pmeta_inl (PlaceGhost x ξ))|]. symmetry. apply (prfn_pmeta_inl (PlaceIn x)). }
    iDestruct (bi.persistent_entails_r _ _ (pctx_fields_frame_bk Ke _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HK)
      with "Fr") as "[Fr ->]".
    iEval (rewrite (pctx_fields_hfat Ke HK) (pctx_fields_hinv Ke iv HK) (pctx_fields_mode Ke m HK)
      (pctx_fields_depth Ke d HK)) in "H".
    iDestruct (ofty_phantom_dep_split m ty α x tπh d g tid _ with "H") as (fbs) "[G Cl]".
    have Hlen : ∀ π, length (PlaceGhostB x ξ π) = length (bt_bytes (tπh π)).
    { intros π. rewrite length_place_ghostb; [|apply sized]. rewrite Hlh syn_vbsize_sized; [done|apply sized]. }
    iDestruct (pctx_obgown_change Ke [] (lty_size (OfTy ty)) (prfn_pmeta (inl (PlaceIn x))) m y ζm q
      (inl (PlaceIn x)) (inl (PlaceGhost x ξ)) tπh (λ π, bt_leaf (PlaceGhostB x ξ π)) _ [] tπ d g tid l None
      eq_refl Hpm' Hpmx with "Fr") as (tπ') "(Fr & %Hb & %Hmk)".
    { split; [left; by apply (hole_kcond_proph _ x _ (PlaceGhostB x ξ))|apply hole_rpin_leaf]. }
    { left. by apply pctx_fields_uexcl. }
    iExists fbs, tπ'. iSplit.
    { iPureIntro. intros π. rewrite (Hb π) (Hmk π) (pctx_fields_region Ke HK) (pctx_fields_rmk Ke _ HK).
      rewrite bt_marks_leaf length_place_ghostb; [done|apply sized]. }
    iFrame "G". iIntros "#⧖ #Obs G".
    iDestruct ("Cl" $! ξ with "⧖ Obs G") as "H'".
    iDestruct (pctx_fields_frame_xh Ke _ _ _ _ _ _ _ _ _ _ _ _ _ (lty_excl (UniqBlocked ty α)) with "Fr") as "Fr"; [done|].
    have Hsh' : prfn_lshape (UniqBlocked ty α) (inl (PlaceGhost x ξ)) by solve_lshape.
    iApply (ltype_obown_gplug_close Ke [] false (UniqBlocked ty α) m (lty_pat (UniqBlocked ty α))
      (inl (PlaceGhost x ξ)) y ζm q (λ π, bt_leaf (PlaceGhostB x ξ π)) [] tπ' d g tid l Hsh'
      (prfn_pmeta_inl (PlaceGhost x ξ))).
    rewrite (pctx_fields_hfat Ke HK) (pctx_fields_hinv Ke iv HK) (pctx_fields_mode Ke m HK)
      (pctx_fields_depth Ke d HK) Hpm'. iSplitL "H'"; [iExact "H'"|iExact "Fr"].
  Qed.

  (** The mask of the element [j ≠ k]: the byte prophecy of the new leaf at its offset. *)
  Lemma elem_absorb_dep_bmask {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) y ζm q ξ l π :
    pctx_fields Ke → ptr_valid_range l (syn_bsize 𝔄) →
    prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceGhost (pctx_get Ke y) ξ))) (syn_bsize 𝔄) π =
      list_inserts (pctx_hole_offset Ke y) (Some <$> PlaceGhostB (pctx_get Ke y) ξ π)
        (prfn_bmask (pctx_rfn Ke y ζm q (inl (PlaceIn (pctx_get Ke y)))) (syn_bsize 𝔄) π) ∧
    pctx_hole_offset Ke y + syn_bsize 𝔇 ≤ syn_bsize 𝔄.
  Proof.
    intros HK Hl.
    have Hl' : ptr_valid_range l (syn_vbsize y) by rewrite syn_vbsize_sized; [done|apply sized].
    have Hreg : pctx_in_region Ke by rewrite pctx_fields_region.
    have [Hsw Htp] := pctx_fields_swf_c Ke HK.
    destruct (pctx_hfits_valid Ke y ζm q l Hreg (pctx_fields_in Ke y HK) Hsw Htp Hl') as (Hf & Hb & Hs).
    have Hpm : prfn_pmeta (inl (PlaceIn (pctx_get Ke y))) = syn_pmeta (pctx_get Ke y).
    { apply (prfn_pmeta_inl (PlaceIn (pctx_get Ke y))). }
    have Hpm' : prfn_pmeta (inl (PlaceGhost (pctx_get Ke y) ξ)) = prfn_pmeta (inl (PlaceIn (pctx_get Ke y))).
    { etrans; [apply (prfn_pmeta_inl (PlaceGhost (pctx_get Ke y) ξ))|]. symmetry.
      apply (prfn_pmeta_inl (PlaceIn (pctx_get Ke y))). }
    rewrite -Hpm in Hf Hs.
    rewrite (prfn_bmask_plug Ke y ζm q _ _ (syn_bsize 𝔄) π Hreg (pctx_fields_in Ke y HK) Hsw Htp Hf Hpm' Hpm
      (pctx_fields_umsep Ke y ζm q HK)).
    rewrite (syn_vbsize_sized y) in Hs Hb; [|apply sized..].
    rewrite (syn_vbsize_sized (pctx_get Ke y)) in Hs Hb; [|apply sized..].
    rewrite Hs prfn_bmask_inl /= fit_length; [done|]. rewrite length_place_ghostb; [done|apply sized].
  Qed.

  (** ** The node *)

  Lemma big_sepL2_of_total {A B} `{!Inhabited B} (Φ: nat → A → B → iProp Σ) (l1: list A) (l2: list B) :
    length l2 = length l1 →
    ([∗ list] j ↦ a ∈ l1, Φ j a (l2 !!! j)) ⊢ [∗ list] j ↦ a; b ∈ l1; l2, Φ j a b.
  Proof.
    revert Φ l2. induction l1 as [|a l1 IH]; intros Φ l2 Hl.
    - destruct l2; [by iIntros|done].
    - destruct l2 as [|b l2]; [done|]. simpl in Hl. rewrite big_sepL_cons big_sepL2_cons.
      iIntros "[$ H]". iApply (IH (λ j, Φ (S j))); [lia|done].
  Qed.

  (** The focused slice place, whose element [k] has a borrowed position [Ke], gives the ghost
      ownership of that position in the other elements (to be shared) and has a new tree, at
      which it becomes the uniform slice place once variables [ξs] resolved to their values are
      given back. *)
  Lemma slice_absorb_dep_split_own {iv: bool} {𝔄 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px
      m ζm ys q (ξs: list positive) tπ d g tid l :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    let k := px_len px 0 in
    pctx_fields Ke → lty_colok false lt = true → length ξs = length ys →
    ptr_valid_range l (length ys * syn_bsize 𝔄) →
    ltype_obownb [] false false false iv (SliceAtLty lt px lt') m (lty_pat (SliceAtLty lt px lt'))
      (lty_rfn (SliceAtLty lt px lt') ys ζm q) tπ d g tid l -∗
    ∃ (fbss: list (list fbyte)) tπ', ⌜k < length ys⌝ ∗
      ⌜hole_cond None (lty_rfn (SliceAtLty lt px lt') ys ζm q)
        (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ tπ'⌝ ∗
      ([∗ list] j ↦ y ∈ ys, if decide (j = k) then emp else ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      (⧖((m + S d) `max` g) -∗
        ([∗ list] j ↦ y ∈ ys, if decide (j = k) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
          ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) -∗
        ltype_obownb [] false false false iv (SliceLty lt') m (lty_pat (SliceLty lt'))
          (lty_rfn (SliceLty lt') ys (col_entries (pctx_path Ke []) q k ξs ++ ζm) q) tπ' d g tid l).
  Proof.
    intros lt lt' k HK Hc Hξl Hl. subst lt lt' k.
    have Hc' : lty_colok false (pctx_plug Ke (UniqBlocked ty α)) = true by eapply lty_colok_plug_fields.
    set sz := syn_bsize 𝔄.
    set ζm' := col_entries (pctx_path Ke []) q (px_len px 0) ξs ++ ζm.
    set f := λ (j: nat) (x: ~~𝔄), if decide (j = px_len px 0)
      then lty_rfn (pctx_plug Ke (UniqBlocked ty α)) x ζm (fcode j ++ q)
      else lty_rfn (pctx_plug Ke (OfTy ty)) x ζm (fcode j ++ q).
    set f' := λ (j: nat) (x: ~~𝔄), lty_rfn (pctx_plug Ke (UniqBlocked ty α)) x ζm' (fcode j ++ q).
    cbn [ltype_obownb lty_pat lty_rfn].
    rewrite /slice_bnode /sliceat_bnode /elems_bnode /pat_nth /=.
    iIntros "([_ %Hk] & %tπs & %Ht & B)". rewrite length_imap in Hk.
    rewrite big_sepL2_imap_l'.
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, ∃ c: list fbyte * proph btree,
      ⌜∀ π, length (bt_bytes (tπj π)) = sz ∧
        brel (prfn_bmask (f j y) sz π) (prfn_bmask (f' j y) sz π)
          (bt_bytes (tπj π)) (bt_bytes (c.2 π)) (bt_marks (tπj π)) (bt_marks (c.2 π))⌝ ∗
      (if decide (j = px_len px 0) then emp else ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) ∗
      (⧖((m + S d) `max` g) -∗
        (if decide (j = px_len px 0) then emp else
          ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) c.1 π⟩ ∗
          ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid) -∗
        ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
          (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) c.2 d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)))%I
      with "[B]" as "B".
    { iApply (big_sepL2_impl with "B"). iIntros "!>" (j y tπj Hy _) "H".
      have Hj : j < length ys by eapply lookup_lt_Some.
      have Hlj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
      { apply (ptr_valid_range_shift _ _ _ _ Hl). nia. }
      have Hne : UIn ≠ UNone by done.
      rewrite /f /f'. destruct (decide (j = px_len px 0)) as [->|Hjk]; iEval (cbv iota) in "H".
      - iEval (rewrite (ltype_obownb_colok_o (iv:=iv) [] false false false (pctx_plug Ke (UniqBlocked ty α))
          m _ _ tπj d g tid _ Hc')) in "H".
        iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_pok_gen true (pctx_plug Ke (UniqBlocked ty α)) [] UIn
          false iv m _ _ tπj d g tid _ Hne (lty_colok_pok _ Hc') (lty_rok_rfn _ _ _ _)) with "H")
          as "[H %Hpin]".
        iExists ([], tπj). iSplit.
        { iPureIntro. intros π. destruct (Hpin π) as [Hbl Hbp].
          have Hlen : length (bt_bytes (tπj π)) = sz by apply (prfn_blen_sized _ _ sized) in Hbl.
          split; [done|]. rewrite lty_rfn_absorb_dep_self. apply brel_self.
          exact (lty_rfn_pinned _ Hc' y ζm (fcode _ ++ q) (tπj π) π Hbp sz). }
        iSplit; [done|]. iIntros "_ _". by rewrite lty_rfn_absorb_dep_self.
      - iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_pok_gen true (pctx_plug Ke (OfTy ty)) [] UIn
          false iv m _ _ tπj d g tid _ Hne (lty_colok_pok _ Hc) (lty_rok_rfn _ _ _ _)) with "H")
          as "[H %Hpin]".
        have [ξ Hξ] : is_Some (ξs !! j) by apply lookup_lt_is_Some_2; lia.
        rewrite (lty_rfn_absorb_dep_other Ke ty α ξs ζm q (px_len px 0) j ξ y Hjk Hξ).
        rewrite (list_lookup_total_correct _ _ _ Hξ).
        iEval (rewrite lty_rfn_plug lty_pat_plug /=) in "H".
        iDestruct (elem_absorb_dep_own Ke ty α m y ζm (fcode j ++ q) ξ tπj d g tid _ HK Hlj with "H")
          as (fbs tπn Htr) "[G Cl]".
        iExists (fbs, tπn). iSplit.
        { iPureIntro. intros π. destruct (Hpin π) as [Hbl Hbp].
          have Hlen : length (bt_bytes (tπj π)) = sz by apply (prfn_blen_sized _ _ sized) in Hbl.
          split; [done|]. destruct (Htr π) as [Hb Hmk]. simpl. rewrite Hb Hmk.
          destruct (elem_absorb_dep_bmask Ke y ζm (fcode j ++ q) ξ _ π HK Hlj) as [Hm Ho].
          have Hpn := lty_rfn_pinned _ Hc y ζm (fcode j ++ q) (tπj π) π Hbp sz.
          rewrite lty_rfn_plug in Hpn |- *. rewrite Hm -(length_place_ghostb (pctx_get Ke y) ξ π); [|apply sized].
          apply brel_inserts; [exact Hpn|by rewrite length_prfn_bmask|].
          rewrite length_place_ghostb; [lia|apply sized]. }
        iFrame "G". iIntros "#⧖ [Obs G]". iEval (rewrite lty_pat_plug). by iApply ("Cl" with "⧖ Obs G"). }
    iDestruct (big_sepL2_exist_l with "B") as (cs Hcl) "B".
    iDestruct (big_sepL2_sep with "B") as "[P B]".
    iDestruct (big_sepL2_sep with "B") as "[Gs Cls]".
    iDestruct (big_sepL2_pure_lookup _ (λ j y tπj, ∀ π, length (bt_bytes (tπj π)) = sz ∧
        brel (prfn_bmask (f j y) sz π) (prfn_bmask (f' j y) sz π)
          (bt_bytes (tπj π)) (bt_bytes ((cs !!! j).2 π)) (bt_marks (tπj π)) (bt_marks ((cs !!! j).2 π)))
      with "P") as %[Hlt Hrel].
    { intros j y tπj _ _. by iIntros "%". }
    rewrite big_sepL2_const_sepL_l. iDestruct "Gs" as "[_ Gs]".
    iExists ((λ c, c.1) <$> cs), (elems_tree ((λ c, c.2) <$> cs)).
    iSplit; [done|]. iSplit.
    { iPureIntro.
      have Hbr : ∀ π, brel (prfn_bmask (inr (imap f ys) : prfn (sliceₛ 𝔄)) (length (bt_bytes (tπ π))) π)
          (prfn_bmask (inr (imap f' ys) : prfn (sliceₛ 𝔄)) (length (bt_bytes (tπ π))) π)
          (bt_bytes (tπ π)) (bt_bytes (elems_tree ((λ c, c.2) <$> cs) π))
          (bt_marks (tπ π)) (bt_marks (elems_tree ((λ c, c.2) <$> cs) π)).
      { intros π. rewrite Ht.
        have Hn : length (bt_bytes (elems_tree tπs π)) = length (imap f ys) * sz.
        { rewrite /elems_tree /= (length_concat_const sz).
          - by rewrite !length_fmap length_imap Hlt.
          - apply Forall_lookup=> j B. rewrite !list_lookup_fmap.
            destruct (tπs !! j) as [tπj|] eqn:Htj; [|done]. intros [= <-].
            have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; eapply lookup_lt_Some.
            by apply (Hrel j y tπj Hy Htj π). }
        have Hn' : length (bt_bytes (elems_tree tπs π)) = length (imap f' ys) * sz by rewrite Hn !length_imap.
        rewrite !prfn_bmask_slice {1}Hn smask_concat Hn' smask_concat.
        rewrite /elems_tree !bt_marks_concat /=.
        apply (brel_concat _ _ _ _ _ _ sz); rewrite ?length_fmap ?length_imap; [lia..|].
        intros j B HB. rewrite !list_lookup_fmap in HB.
        destruct (tπs !! j) as [tπj|] eqn:Htj; [|done]. injection HB as <-.
        have [y Hy] : is_Some (ys !! j) by apply lookup_lt_is_Some_2; rewrite Hlt; eapply lookup_lt_Some.
        have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
        destruct (Hrel j y tπj Hy Htj π) as [Hlen Hb].
        rewrite (list_lookup_total_correct _ _ _ Hc0) in Hb.
        erewrite (list_lookup_total_correct (_ <$> imap f ys) j); [|by rewrite list_lookup_fmap list_lookup_imap Hy].
        erewrite (list_lookup_total_correct (_ <$> imap f' ys) j); [|by rewrite list_lookup_fmap list_lookup_imap Hy].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> tπs)) j); [|by rewrite !list_lookup_fmap Htj].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> (_ <$> cs))) j); [|by rewrite !list_lookup_fmap Hc0].
        erewrite (list_lookup_total_correct (_ <$> (_ <$> (_ <$> cs))) j); [|by rewrite !list_lookup_fmap Hc0].
        simpl. have Hl' : length (bt_bytes (c.2 π)) = sz by rewrite (proj1 Hb) length_bover.
        rewrite !length_prfn_bmask !length_bt_marks Hl' Hlen. do 5 (split; [done|]). exact Hb. }
      split; [left; intros π; destruct (Hbr π) as (? & ? & ?); by split|].
      intros π. by destruct (Hbr π) as (? & ? & ?). }
    iFrame "Gs". iIntros "#⧖ Ins".
    iAssert ([∗ list] j ↦ y; tπj ∈ ys; tπs, if decide (j = px_len px 0) then emp else
      ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (cs !!! j).1 π⟩ ∗
      ▷^m ty.(ty_gho_own) (pctx_get Ke y) d g tid)%I with "[Ins]" as "Ins".
    { rewrite big_sepL2_const_sepL_l. iSplit; [done|]. iApply (big_sepL_impl with "Ins").
      iIntros "!>" (j y Hy) "H". have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      by rewrite (list_lookup_total_correct ((λ c, c.1) <$> cs) j c.1) ?(list_lookup_total_correct _ _ _ Hc0) //
        list_lookup_fmap Hc0. }
    iDestruct (big_sepL2_sep_2 with "Ins Cls") as "N".
    iAssert ([∗ list] j ↦ y ∈ ys, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) (((λ c, c.2) <$> cs) !!! j) d g tid
      (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[N]" as "N".
    { rewrite big_sepL2_const_sepL_l. iDestruct "N" as "[_ N]". iApply (big_sepL_impl with "N").
      iIntros "!>" (j y Hy) "[In Cl]". have [c Hc0] : is_Some (cs !! j) by apply lookup_lt_is_Some_2; rewrite Hcl; eapply lookup_lt_Some.
      rewrite (list_lookup_total_correct ((λ c, c.2) <$> cs) j c.2); [|by rewrite list_lookup_fmap Hc0].
      rewrite (list_lookup_total_correct _ _ _ Hc0). by iApply ("Cl" with "⧖ In"). }
    iDestruct (big_sepL2_of_total (λ j y tπj, ltype_obownb [] true false false iv (pctx_plug Ke (UniqBlocked ty α)) m
      (lty_pat (pctx_plug Ke (UniqBlocked ty α))) (f' j y) tπj d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))
      ys ((λ c, c.2) <$> cs) with "N") as "N"; [by rewrite length_fmap|].
    iExists ((λ c, c.2) <$> cs). iSplit; [done|]. by rewrite big_sepL2_imap_l'.
  Qed.

  (** ** The conversion in [Owned] mode *)

  Lemma pctx_fat_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_fat K b = true → pctx_uexcl K.
  Proof.
    induction K; simpl; intros H; try discriminate; try done.
    - apply andb_true_iff in H as [_ H]. by eapply IHK.
    - by eapply IHK.
  Qed.

  Lemma pctx_ltail_hasptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_ltail K = true → pctx_hasptr K = true.
  Proof. induction K; simpl; intros H; try discriminate; try done; by apply IHK. Qed.

  Lemma pctx_ltail_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_ltail K = true → PctxUExcl K.
  Proof.
    rewrite /PctxUExcl. induction K; simpl; intros H; try discriminate; try by apply IHK.
    - apply orb_true_iff in H as [H|H]; [by eapply pctx_fat_uexcl|by apply IHK].
    - apply orb_true_iff in H as [H|H]; [|by apply IHK].
      apply andb_true_iff in H as [_ H]. by eapply pctx_fat_uexcl.
    - rewrite pctx_ltail_hasptr //=. by apply IHK.
  Qed.

  Lemma vplace_conv_slice_absorb_dep_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} (K: pctx (sliceₛ 𝔄) 𝔅)
      `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) α px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty α) in
    pctx_ltail K = true → pctx_fields Ke → lty_colok false lt = true →
    vplace_conv_genmW K (SliceAtLty lt px lt') (SliceLty lt')
      (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _: plist (~~) [], True) (λ _ _ _, True) True (ty_lft ty).
  Proof.
    intros lt lt' Htl HK Hc. subst lt lt'.
    split; [intros Hx; by rewrite (pctx_ltail_xseen K Htl) in Hx|].
    iIntros (Huk xl x ζm dh gh D tid lh tπh bkh G E _ _ ? HE Hdl [Hdh Hgh] Hvf Hvl)
      "#LFT #PROPH #UNIQ #TIME _ #Gk G #⧖D £ ⧗ H".
    have Hu := pctx_ltail_uend K Htl.
    have Hvt : pctx_vfat K = true by apply pctx_ltail_vfat.
    set ys := pctx_get K x. set q := pctx_vpath K.
    set X := SliceAtLty (pctx_plug Ke (OfTy ty)) px (pctx_plug Ke (UniqBlocked ty α)).
    set X' := SliceLty (pctx_plug Ke (UniqBlocked ty α)).
    set m := pctx_hmode K 0.
    have Hm : m ≤ D by have := pctx_hmode_le K 0; lia.
    rewrite (pctx_kind_owned K) //. cbn [hole_bown hole_ok]. rewrite Hvt. rewrite Hvt in Hvf.
    rewrite (Hvf I).
    rewrite (ltype_bown_nonleaf false X) // (ltype_bown_nonleaf false X') //.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    iMod (proph_intro_uniq_list E ys (pctx_get Ke) with "PROPH") as (ξs Hξl) "Toks"; [solve_ndisj|].
    have Hvl' : ptr_valid_range lh (length ys * syn_bsize 𝔄) by exact Hvl.
    iDestruct (slice_absorb_dep_split_own Ke ty α px m ζm ys q ξs tπh dh gh tid lh HK Hc Hξl Hvl' with "H")
      as (fbss tπ' Hk Hcond) "[Gs Cl]".
    set vars := imap (λ j y, uniq_prvar (pctx_get Ke y) (ξs !!! j)) ys.
    iDestruct (big_sepL_sep with "Toks") as "[Toks #Cs]".
    iAssert (1:+[vars])%I with "[Toks]" as "Toks"; [by rewrite /vars big_sepL_imap'|].
    iEval (rewrite -(Qp.div_2 1)) in "Toks". iDestruct "Toks" as "[Tk1 Tk2]".
    iModIntro. iSplit; [done|]. iExists ξs, vars, (1/2)%Qp, tπ'. iSplit; [done|].
    iSplitR.
    { iApply proph_obs_true=> π. cbn [lty_rfn prfn_den sem_pmeta]. by rewrite !length_fmap !length_imap. }
    iSplit; [iPureIntro; intros ζl Hr; by apply prfn_rsv_absorb_dep|].
    iSplit; [iPureIntro; split; [exact Hcond|left; by apply pctx_ltail_uexcl]|].
    iFrame "Tk1". iIntros "Tk1".
    iAssert (1:+[vars])%I with "[Tk1 Tk2]" as "Tk".
    { iEval (rewrite -(Qp.div_2 1)). iSplitL "Tk1"; [iExact "Tk1"|iExact "Tk2"]. }
    iEval (rewrite /vars big_sepL_imap') in "Tk".
    (* The guard of the lifetime of the type, for the share. *)
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Gh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gk").
      iApply llftl_intersect_incl_r. }
    (* The credits: [m] for the laters of the ghost ownership, a batch for the share, and the
       receipt of the depths of the new leaves. *)
    iDestruct (lc_weaken m with "£") as "£m"; [lia|].
    iDestruct (cumulative_time_receipt_mono (1 + (D + 1)) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep 1 (D + 1) with "⧗") as "[⧗1 ⧗r]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗1 ⧖D") as "[_ £a]"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗r ⧖D") as "#⧖'"; [solve_ndisj|].
    iAssert (⧖((m + S dh) `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖'"). lia. }
    iAssert (▷^m [∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      ty.(ty_gho_own) (pctx_get Ke y) dh gh tid)%I with "[Gs]" as "Gs".
    { rewrite big_sepL_laterN. iApply (big_sepL_impl with "Gs"). iIntros "!>" (j y _) "H".
      case_decide; [iApply bi.laterN_intro; done|done]. }
    iMod (lc_fupd_elim_laterN _ _ m with "£m [Gs]") as "Gs".
    { iNext. iExact "Gs". }
    set f := λ (j: nat) (y: ~~𝔄), if decide (j = px_len px 0) then None else Some (j, y).
    iAssert ([∗ list] w ∈ omap id (imap f ys),
      proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
      1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid)%I
      with "[Tk Gs]" as "W".
    { iApply (big_sepL_omap_sel f (λ j y, if decide (j = px_len px 0) then emp else
        proph_constr (uniq_prvar (pctx_get Ke y) (ξs !!! j)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke y) (ξs !!! j)] ∗ ty.(ty_gho_own) (pctx_get Ke y) dh gh tid)%I
        (λ w, proph_constr (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) (λ _, True%type) ∗
        1:[uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)] ∗ ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid)%I).
      { intros j y. rewrite /f. by case_decide. }
      iCombine "Cs Tk Gs" as "L". rewrite -!big_sepL_sep.
      iApply (big_sepL_impl with "L"). iIntros "!>" (j y _) "(C & T & G)".
      case_decide; [done|]. iFrame. }
    iMod (share_resolve_list ty E (omap id (imap f ys)) (λ w, pctx_get Ke w.2) (λ w, fbss !!! w.1)
      (λ w, ξs !!! w.1) dh gh tid (fractional.half γh) D with "LFT PROPH Hty H2 £a W")
      as "[H2 W]"; [solve_ndisj|lia|lia|].
    iAssert ([∗ list] j ↦ y ∈ ys, if decide (j = px_len px 0) then emp else
      ⟨π, π (uniq_prvar (pctx_get Ke y) (ξs !!! j)) = phantom_cell (pctx_get Ke y) (fbss !!! j) π⟩ ∗
      ty.(ty_gho_own) (pctx_get Ke y) dh gh tid)%I with "[W]" as "Ins".
    { iApply (big_sepL_omap_sel f _ (λ w, ty.(ty_gho_own) (pctx_get Ke w.2) dh gh tid ∗
        ⟨π, π (uniq_prvar (pctx_get Ke w.2) (ξs !!! w.1)) = phantom_cell (pctx_get Ke w.2) (fbss !!! w.1) π⟩)%I);
        [|iExact "W"].
      intros j y. rewrite /f. case_decide; [done|]. simpl. by rewrite comm. }
    iAssert ⟨π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
      (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩%I as "#ObΦ".
    { iClear "Cs". iAssert ([∗ list] j ↦ y ∈ ys, ⟨π, j ≠ px_len px 0 →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π⟩)%I with "[Ins]" as "Os".
      { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide as Hj.
        - iApply proph_obs_true=> π Hn. done.
        - iDestruct "H" as "[O _]". iApply (proph_obs_impl with "O")=> π -> _. done. }
      iDestruct (proph_obs_big_sepL with "Os") as "O". iApply (proph_obs_impl with "O")=> π Hall j y Hj Hy.
      by apply (Hall j y Hy). }
    iDestruct ("Cl" with "⧖h [Ins]") as "N".
    { iApply (big_sepL_impl with "Ins"). iIntros "!>" (j y _) "H". case_decide; [done|].
      iDestruct "H" as "[$ H]". by iApply bi.laterN_intro. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iFrame "N G ObΦ".
  Qed.

  (** ** The rule *)

  (** The absorb at a slice-typed hole in [Owned] mode (the pointee of a box, [pctx_ltail]), for
      any leaf type: the other elements get a blocked leaf from which nothing was lent at the
      borrowed position [Ke] of the focused element, refined by a fresh variable each
      ([ξs !!! j]), resolved to the current value of the leaf (shared at a fresh lifetime, which
      needs the lifetime of the type alive) and reserved by the enclosing unique borrows; the
      blocking map gets their entries ([col_entries]). *)
  Lemma ghost_vplace_slice_absorb_dep_own {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_fields Ke → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L (ty_lft ty) →
    vplace_ghost E L p (pctx_plug K (SliceAtLty lt px lt')) +[] (pctx_plug K (SliceLty lt')) +[] 2
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof.
    intros lt lt' HK Hc Hh Htl Alv Alvt.
    have Hc' : lty_colok false lt' = true by eapply lty_colok_plug_fields.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_genmW E L p K (SliceAtLty lt px lt') (SliceLty lt')
      +[] +[] -[] (λ ξs _ ζm, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ ζm)
      (λ ξs ys _, length ξs = length ys)
      (λ ξs ys _ π, ∀ j y, j ≠ px_len px 0 → ys !! j = Some y →
        (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π)
      (λ _, True) (λ _ _ _, True) True 0 (ty_lft ty))].
    - intros post [a []] mask π Hpost. split; [done|]. intros _ ξs Hl Hπ. by apply Hpost.
    - exact Alv.
    - exact Alvt.
    - cbn [lty_fold]. f_equal. by apply lty_fold_plug_eq'.
    - done.
    - rewrite Nat.add_0_r. by apply lty_num_receipts_absorb.
    - apply lty_blk_ok_absorb.
    - done.
    - intros _ _. apply lty_wf_to_all=> s. by apply lty_wfg_slice_absorb.
    - intros ξs y ζm t Ht. rewrite blk_lookup_opt_app blk_lookup_opt_col_entries_from_out //.
      intros j _ _ ->. apply (Ht (pctx_path Ke [] ++ fcode j)). by rewrite -app_assoc.
    - by iIntros.
    - by apply vplace_conv_slice_absorb_dep_own.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_absorb_dep_own_instr {𝔄 𝔅 𝔇} `{!Sized 𝔄} `{!Sized 𝔇} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K} (Ke: pctx 𝔇 𝔄) (ty: type 𝔇) κ px :
    let lt := pctx_plug Ke (OfTy ty) in
    let lt' := pctx_plug Ke (UniqBlocked ty κ) in
    pctx_fields Ke → lty_colok false lt = true → pctx_hnsl K → pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (SliceAtLty lt px lt')] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (SliceLty lt')])
      (λ post '-[a], λ mask π, ∀ ξs, length ξs = length (pctx_get K a.1) →
        (∀ j y, j ≠ px_len px 0 → pctx_get K a.1 !! j = Some y →
          (π (uniq_prvar (pctx_get Ke y) (ξs !!! j))).1 = vπ (pctx_get Ke y) π) →
        post -[(a.1, col_entries (pctx_path Ke []) (pctx_vpath K) (px_len px 0) ξs ++ a.2)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply ghost_vplace_slice_absorb_dep_own. Qed.

End absorb_dep_own.
