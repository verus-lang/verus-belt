(** * Splits and joins of uniform slice places with blocked columns

A uniform slice place [SliceLty lte] whose elements have blocked leaves (columns blocked by
[type_vplace_slice_absorb_instr]) is split into [ConcatLty (SliceLty lte) (SliceLty lte) px]
and joined back, also at the hole of concatenation steps [Ks] (a part of a split slice place).
The elements are refined at their paths: element [j] of a slice place at [q] at [fcode j ++ q],
element [j] of the part [b] of a split slice place at [fcode j ++ fcode b ++ q] (the refinement
of [ConcatLty], [lpath.v]). The entries of the blocking map at the paths of the elements are
therefore re-keyed by the split and the join ([blk_split_rel]); the second part holds the
receipts of the columns again, minted by the [Skip]s of the split. A sub-slice of known length
is also converted to the array place of its elements and back ([ArrayLty k lte]: the elements
at the same paths, so without re-keying; the receipts of the elements minted by the [Skip]s). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export slice_absorb_place.
From lrust.typing Require Import type_context programs lft_contexts own value_ctx int.
Set Default Proof Using "Type".
Local Open Scope nat_scope.

(** ** Paths of elements *)

(** The blocking map [ζm'] of the parts of a slice place at [q] split at [k], related to the map
    [ζm] of the whole slice place: the same entries at the paths not below [q]; at the paths
    below the element [j] of the first part ([j < k]) the entries below the element [j] of the
    whole, and below the element [j] of the second part those below the element [k + j]. *)
Definition blk_split_rel (q: lpath) (k: nat) (ζm ζm': blk_map) : Prop :=
  (∀ t, (∀ s, t ≠ s ++ q) → blk_lookup_opt ζm' t = blk_lookup_opt ζm t) ∧
  (∀ r j, j < k → blk_lookup_opt ζm' (r ++ fcode j ++ fcode 0 ++ q) = blk_lookup_opt ζm (r ++ fcode j ++ q)) ∧
  (∀ r j, blk_lookup_opt ζm' (r ++ fcode j ++ fcode 1 ++ q) = blk_lookup_opt ζm (r ++ fcode (k + j) ++ q)).

(** Decoding [r ++ fcode j] from its reverse. *)
Fixpoint ftail_rev (s: lpath) : option (nat * lpath) :=
  match s with
  | [] => None
  | true :: s' => (λ '(j, r), (S j, r)) <$> ftail_rev s'
  | false :: s' => Some (0, s')
  end.

(** [q] is a suffix of [t]. *)
Definition has_sfx (q t: lpath) : Prop := length q ≤ length t ∧ drop (length t - length q) t = q.
Global Instance has_sfx_dec q t : Decision (has_sfx q t).
Proof. rewrite /has_sfx. apply _. Defined.

(** Decoding [t = r ++ fcode j ++ q] into [(r, j)]. *)
Definition fdec (q t: lpath) : option (lpath * nat) :=
  if decide (has_sfx q t)
  then (λ '(j, rr), (reverse rr, j)) <$> ftail_rev (reverse (take (length t - length q) t))
  else None.

(** The re-keying of a blocking map along a partial function on paths (the entries at paths
    without an image are dropped). *)
Definition blk_rekey (f: lpath → option lpath) (ζm: blk_map) : blk_map :=
  omap (λ e, (λ t, (t, e.2)) <$> f e.1) ζm.

(** The keys of the split at [k] of a slice place at [q], and of the join. *)
Definition split_key (q: lpath) (k: nat) (t: lpath) : option lpath :=
  match fdec q t with
  | Some (r, j) => Some (r ++ (if decide (j < k) then fcode j ++ fcode 0 else fcode (j - k) ++ fcode 1) ++ q)
  | None => if decide (has_sfx q t) then None else Some t
  end.

Definition join_key (q: lpath) (k: nat) (t: lpath) : option lpath :=
  match fdec q t with
  | Some (s, b) =>
      match fdec [] s with
      | Some (r, j) =>
          if decide (b = 0 ∧ j < k) then Some (r ++ fcode j ++ q)
          else if decide (b = 1) then Some (r ++ fcode (k + j) ++ q) else None
      | None => None
      end
  | None => if decide (has_sfx q t) then None else Some t
  end.

Lemma ftail_rev_app j rr : ftail_rev (replicate j true ++ false :: rr) = Some (j, rr).
Proof. induction j as [|j IH]; [done|]. by rewrite /= IH. Qed.

Lemma ftail_rev_inv s j rr : ftail_rev s = Some (j, rr) → s = replicate j true ++ false :: rr.
Proof.
  induction s as [|[] s IH] in j |- *; simpl; [done| |by intros [= <- <-]].
  destruct (ftail_rev s) as [[j' r']|] eqn:E; [|done]. simpl. intros [= <- <-].
  by rewrite (IH j').
Qed.

Lemma has_sfx_app s q : has_sfx q (s ++ q).
Proof.
  split; [rewrite length_app; lia|]. have -> : length (s ++ q) - length q = length s by rewrite length_app; lia.
  by rewrite drop_app_length.
Qed.

Lemma has_sfx_inv q t : has_sfx q t → ∃ s, t = s ++ q.
Proof. intros [_ Hd]. exists (take (length t - length q) t). by rewrite -{1}(take_drop (length t - length q) t) Hd. Qed.

Lemma fdec_app r j q : fdec q (r ++ fcode j ++ q) = Some (r, j).
Proof.
  rewrite /fdec decide_True; [|rewrite app_assoc; apply has_sfx_app].
  have -> : length (r ++ fcode j ++ q) - length q = length (r ++ fcode j) by rewrite !length_app; lia.
  rewrite app_assoc take_app_length /fcode reverse_app reverse_cons reverse_replicate -app_assoc /=.
  by rewrite ftail_rev_app /= reverse_involutive.
Qed.

Lemma fdec_inv q t r j : fdec q t = Some (r, j) → t = r ++ fcode j ++ q.
Proof.
  rewrite /fdec. case_decide as Hd; [|done]. destruct Hd as [_ Hd].
  destruct (ftail_rev _) as [[j' rr]|] eqn:E; [|done]. simpl. intros [= <- <-].
  apply ftail_rev_inv in E.
  have Ht : take (length t - length q) t = reverse (replicate j' true ++ false :: rr).
  { by rewrite -E reverse_involutive. }
  rewrite reverse_app reverse_cons reverse_replicate in Ht.
  rewrite -{1}(take_drop (length t - length q) t) Ht Hd /fcode. by rewrite -!app_assoc.
Qed.

Lemma fdec_nil_app r j : fdec [] (r ++ fcode j) = Some (r, j).
Proof. have := fdec_app r j []. by rewrite app_nil_r. Qed.

Lemma fdec_none q t : fdec q t = None → ¬ has_sfx q t ∨ (∀ r j, t ≠ r ++ fcode j ++ q).
Proof.
  intros Hn. destruct (decide (has_sfx q t)) as [Hs|]; [right|by left].
  intros r j ->. by rewrite fdec_app in Hn.
Qed.

Lemma split_key_elem q k r j :
  split_key q k (r ++ fcode j ++ q) =
    Some (r ++ (if decide (j < k) then fcode j ++ fcode 0 else fcode (j - k) ++ fcode 1) ++ q).
Proof. by rewrite /split_key fdec_app. Qed.

Lemma split_key_out q k t : (∀ s, t ≠ s ++ q) → split_key q k t = Some t.
Proof.
  intros Ht. have Hs : ¬ has_sfx q t. { intros (s & ->)%has_sfx_inv. by apply (Ht s). }
  rewrite /split_key. destruct (fdec q t) as [[r j]|] eqn:E.
  - apply fdec_inv in E as ->. exfalso. apply (Ht (r ++ fcode j)). by rewrite -app_assoc.
  - case_decide; [contradiction|done].
Qed.

Lemma join_key_elem0 q k r j : j < k → join_key q k (r ++ fcode j ++ fcode 0 ++ q) = Some (r ++ fcode j ++ q).
Proof.
  intros Hj. rewrite /join_key app_assoc fdec_app. cbn iota beta. rewrite fdec_nil_app. cbn iota beta.
  rewrite decide_True //.
Qed.

Lemma join_key_elem1 q k r j : join_key q k (r ++ fcode j ++ fcode 1 ++ q) = Some (r ++ fcode (k + j) ++ q).
Proof.
  rewrite /join_key app_assoc fdec_app. cbn iota beta. rewrite fdec_nil_app. cbn iota beta.
  repeat case_decide; try lia. done.
Qed.

Lemma join_key_out q k t : (∀ s, t ≠ s ++ q) → join_key q k t = Some t.
Proof.
  intros Ht. have Hs : ¬ has_sfx q t. { intros (s & ->)%has_sfx_inv. by apply (Ht s). }
  rewrite /join_key. destruct (fdec q t) as [[r j]|] eqn:E.
  - apply fdec_inv in E as ->. exfalso. apply (Ht (r ++ fcode j)). by rewrite -app_assoc.
  - case_decide; [contradiction|done].
Qed.

(** The split and the join undo each other on the paths they keep. *)
Lemma join_split_key q k t u : split_key q k t = Some u → join_key q k u = Some t.
Proof.
  destruct (fdec q t) as [[r j]|] eqn:E.
  - apply fdec_inv in E as ->. rewrite split_key_elem. assert (j < k ∨ ¬ j < k) as [Hj|Hj] by lia.
    + rewrite decide_True //. intros [= <-]. by rewrite -app_assoc join_key_elem0.
    + rewrite decide_False //. intros [= <-]. rewrite -app_assoc join_key_elem1. do 4 f_equal. lia.
  - rewrite /split_key E. case_decide as Hs; [done|]. intros [= <-]. rewrite /join_key E.
    case_decide; [contradiction|done].
Qed.

Lemma split_join_key q k t u : join_key q k t = Some u → split_key q k u = Some t.
Proof.
  rewrite /join_key. destruct (fdec q t) as [[s b]|] eqn:E.
  - apply fdec_inv in E as ->. destruct (fdec [] s) as [[r j]|] eqn:E'; [|done].
    apply fdec_inv in E' as ->. rewrite app_nil_r. case_decide as Hb.
    + destruct Hb as [-> Hj]. intros [= <-]. rewrite split_key_elem decide_True //. by rewrite -!app_assoc.
    + case_decide as Hb'; [|done]. subst b. intros [= <-]. rewrite split_key_elem decide_False; [|lia].
      rewrite -!app_assoc. do 4 f_equal. lia.
  - case_decide as Hs; [done|]. intros [= <-]. rewrite /split_key E. case_decide; [contradiction|done].
Qed.

Lemma blk_lookup_opt_rekey (f: lpath → option lpath) ζm t u :
  (∀ t', f t' = Some u → t' = t) → f t = Some u →
  blk_lookup_opt (blk_rekey f ζm) u = blk_lookup_opt ζm t.
Proof.
  intros Hinj Ht. induction ζm as [|[p ζi] ζm IH]; [done|]. rewrite /blk_rekey /=.
  destruct (f p) as [u'|] eqn:Hp; simpl.
  - case_decide as Hu; case_decide as Hq; subst.
    + done.
    + exfalso. apply Hq. symmetry. by apply Hinj.
    + exfalso. rewrite Ht in Hp. injection Hp as ->. done.
    + exact IH.
  - rewrite decide_False; [exact IH|]. intros ->. by rewrite Ht in Hp.
Qed.

Lemma blk_split_rel_split q k ζm : blk_split_rel q k ζm (blk_rekey (split_key q k) ζm).
Proof.
  have Hinj : ∀ t t' u, split_key q k t = Some u → split_key q k t' = Some u → t' = t.
  { intros t t' u H H'. apply join_split_key in H, H'. by rewrite H in H'; injection H'. }
  split_and!.
  - intros t Ht. apply blk_lookup_opt_rekey; [|by apply split_key_out]. intros t' H'.
    apply (Hinj t t' t); [by apply split_key_out|done].
  - intros r j Hj. apply blk_lookup_opt_rekey; [|rewrite split_key_elem decide_True //; by rewrite -app_assoc].
    intros t' H'. apply (Hinj (r ++ fcode j ++ q) t' (r ++ fcode j ++ fcode 0 ++ q)); [|done].
    rewrite split_key_elem decide_True //. by rewrite -app_assoc.
  - intros r j. have He : split_key q k (r ++ fcode (k + j) ++ q) = Some (r ++ fcode j ++ fcode 1 ++ q).
    { rewrite split_key_elem decide_False; [|lia]. rewrite -app_assoc. do 4 f_equal. lia. }
    apply blk_lookup_opt_rekey; [|done]. intros t' H'. by apply (Hinj _ _ _ He).
Qed.

Lemma blk_split_rel_join q k ζm : blk_split_rel q k (blk_rekey (join_key q k) ζm) ζm.
Proof.
  have Hinj : ∀ t t' u, join_key q k t = Some u → join_key q k t' = Some u → t' = t.
  { intros t t' u H H'. apply split_join_key in H, H'. by rewrite H in H'; injection H'. }
  split_and!.
  - intros t Ht. symmetry. apply blk_lookup_opt_rekey; [|by apply join_key_out]. intros t' H'.
    apply (Hinj t t' t); [by apply join_key_out|done].
  - intros r j Hj. symmetry. apply blk_lookup_opt_rekey; [|by apply join_key_elem0].
    intros t' H'. apply (Hinj (r ++ fcode j ++ fcode 0 ++ q) t' (r ++ fcode j ++ q)); [by apply join_key_elem0|done].
  - intros r j. symmetry. apply blk_lookup_opt_rekey; [|by apply join_key_elem1].
    intros t' H'. apply (Hinj (r ++ fcode j ++ fcode 1 ++ q) t' (r ++ fcode (k + j) ++ q)); [by apply join_key_elem1|done].
Qed.

(** A split and the join back: the lookups below the elements of the whole slice place are
    those before the split if the maps of the parts agree below their elements. *)
Lemma blk_split_rel_roundtrip q k ζm ζm1 ζm1' ζm' r j :
  blk_split_rel q k ζm ζm1 → blk_split_rel q k ζm' ζm1' →
  (∀ r' j' b, blk_lookup_opt ζm1' (r' ++ fcode j' ++ fcode b ++ q) =
    blk_lookup_opt ζm1 (r' ++ fcode j' ++ fcode b ++ q)) →
  blk_lookup_opt ζm' (r ++ fcode j ++ q) = blk_lookup_opt ζm (r ++ fcode j ++ q).
Proof.
  intros (_ & A0 & A1) (_ & B0 & B1) H. destruct (decide (j < k)) as [Hj|Hj].
  - by rewrite -B0 // H A0.
  - have -> : j = k + (j - k) by lia. by rewrite -B1 H A1.
Qed.

(** The lookups at the paths below the elements of the parts outside the part [1] of a split
    slice place at [fcode 1 ++ q] do not change by [blk_split_rel] there. *)
Lemma blk_split_rel_part0 q k ζm ζm' r j b :
  b ≠ 1 → blk_split_rel (fcode 1 ++ q) k ζm ζm' →
  blk_lookup_opt ζm' (r ++ fcode j ++ fcode b ++ q) = blk_lookup_opt ζm (r ++ fcode j ++ fcode b ++ q).
Proof.
  intros Hb [Hr _]. apply Hr=> s Hs.
  apply (fcode_suffix_ne (r ++ fcode j) s q b 1 Hb). by rewrite -app_assoc.
Qed.

Lemma blk_lookup_opt_eq2 ζm ζm' q q' :
  blk_lookup_opt ζm q = blk_lookup_opt ζm' q' → blk_lookup ζm q = blk_lookup ζm' q'.
Proof.
  have H : ∀ ζm q, blk_lookup_opt ζm q = None → blk_lookup ζm q = 1%positive.
  { intros ζm0 q0. induction ζm0 as [|[p ζi] ζm0 IH]; [done|]. simpl. case_decide; [done|]. apply IH. }
  intros Heq. destruct (blk_lookup_opt ζm q) as [ζi|] eqn:E.
  - rewrite (blk_lookup_opt_Some _ _ _ E). symmetry. apply blk_lookup_opt_Some. by rewrite -Heq.
  - rewrite H // H //.
Qed.

Section slice_split_place.
  Context `{!typeG Σ}.

  (** ** Refinements *)

  (** The refinement of a place at [q] and the map [ζm] is that at [q'] and [ζm'] if the maps
      agree below the two paths. *)
  Lemma lty_rfn_blk_irrel_path {𝔄} (lt: lty 𝔄) x ζm ζm' q q' :
    (∀ r, blk_lookup_opt ζm (r ++ q) = blk_lookup_opt ζm' (r ++ q')) →
    lty_rfn lt x ζm q = lty_rfn lt x ζm' q'.
  Proof.
    have Hsh : ∀ (s q q': lpath), (∀ r, blk_lookup_opt ζm (r ++ q) = blk_lookup_opt ζm' (r ++ q')) →
      ∀ r, blk_lookup_opt ζm (r ++ s ++ q) = blk_lookup_opt ζm' (r ++ s ++ q').
    { intros s0 q0 q1 Heq r. rewrite !app_assoc. apply Heq. }
    revert x q q'. induction 𝔄, lt as [| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH| | |𝔄 lt κ IH| |𝔄 lte IHe|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n Hn ty lt IH|𝔄l UL tyl lts IH|𝔄 lto tyo κo κlo IHo|𝔄 tyd αd|Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX]
      using lty_ind'; intros x q q' Heq; simpl; [done| | | | |by apply IHc| |done|done| |done| | | | | |first [done|by apply IHo|by erewrite IHo|idtac]|done| | |done| ].
    - have H0 := Heq []. simpl in H0. by rewrite /blk_rfn H0 (blk_lookup_opt_eq2 _ _ _ _ H0).
    - by rewrite (IH _ (false :: q) (false :: q')); [|apply (Hsh [false])].
    - by rewrite (IH _ (false :: q) (false :: q')); [|apply (Hsh [false])].
    - f_equal. change (plist (~~) 𝔄l) in x. clear L. generalize 0%nat. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'] in x |- *;
        intros j; [done|]. simpl. rewrite IH' (Hlt _ (fcode j ++ q) (fcode j ++ q')); [done|].
      by apply (Hsh (fcode j)).
    - destruct (psum_proj i x); [|done].
      by rewrite (IH _ (false :: q) (false :: q')); [|apply (Hsh [false])].
    - by rewrite (IH _ (false :: q) (false :: q')); [|apply (Hsh [false])].
    - f_equal. apply imap_ext=> j y _. apply IHe. by apply (Hsh (fcode j)).
    - f_equal. f_equal. apply imap_ext=> j y _. apply IH. by apply (Hsh (fcode j)).
    - rewrite (IH1 _ (fcode 0 ++ q) (fcode 0 ++ q')); [|by apply (Hsh (fcode 0))].
      by rewrite (IH2 _ (fcode 1 ++ q) (fcode 1 ++ q')); [|apply (Hsh (fcode 1))].
    - by rewrite (IH _ (fcode 0 ++ q) (fcode 0 ++ q')); [|apply (Hsh (fcode 0))].
    - case_decide; [|done]. do 2 f_equal. apply plist_eq_lookup=> k.
      rewrite !urfn_entries_lookup !hmap_hlookup.
      have Hk := HForall_hlookup _ _ k IH. destruct (lts +!! k) as [lt|]; [|done].
      cbn beta iota. case_match; [|done]. f_equal. apply (Hk lt eq_refl). by apply (Hsh (fcode (0 + k))).
    - by rewrite (IHa _ (fcode 0 ++ q) (fcode 0 ++ q')); [|apply (Hsh (fcode 0))].
    - destruct (to_xsum x) as [j y]. rewrite !hmap_hlookup. f_equal.
      apply (HForall_hlookup _ _ j IHs). by apply (Hsh [false]).
    - f_equal. apply imap_ext=> j y _.
      destruct (decide _); [apply IHX|apply IHS]; by apply (Hsh (fcode j)).
  Qed.

  Lemma imap_split_take {𝔄} (lt: lty 𝔄) (ys: list (~~𝔄)) ζm ζm' q k :
    blk_split_rel q k ζm ζm' →
    imap (λ j x, lty_rfn lt x ζm' (fcode j ++ fcode 0 ++ q)) (take k ys) =
      take k (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) ys).
  Proof.
    intros (_ & H0 & _). apply list_eq=> i. rewrite list_lookup_imap.
    destruct (decide (i < k)) as [Hi|Hi].
    - rewrite !lookup_take // list_lookup_imap. destruct (ys !! i); [|done]. simpl. f_equal.
      apply lty_rfn_blk_irrel_path=> r. have Hx := H0 r i Hi. rewrite /fcode /= in Hx. by rewrite Hx.
    - rewrite !lookup_take_ge //; lia.
  Qed.

  Lemma imap_split_drop {𝔄} (lt: lty 𝔄) (ys: list (~~𝔄)) ζm ζm' q k :
    blk_split_rel q k ζm ζm' →
    imap (λ j x, lty_rfn lt x ζm' (fcode j ++ fcode 1 ++ q)) (drop k ys) =
      drop k (imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) ys).
  Proof.
    intros (_ & _ & H1). apply list_eq=> i. rewrite list_lookup_imap !lookup_drop list_lookup_imap.
    destruct (ys !! (k + i)); [|done]. simpl. f_equal.
    apply lty_rfn_blk_irrel_path=> r. have Hx := H1 r i. rewrite /fcode /= in Hx. by rewrite Hx.
  Qed.

  (** The refinement of the split slice place at the re-keyed map is that of the whole. *)
  Lemma lty_rfn_split_rel {𝔄} (lt: lty 𝔄) px ys ζm ζm' q :
    blk_split_rel q (px_len px (length ys)) ζm ζm' →
    lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm' q = lty_rfn (SliceLty lt) ys ζm q.
  Proof.
    intros Hr. cbn [lty_rfn prfn_list]. rewrite (imap_split_take _ _ ζm) // (imap_split_drop _ _ ζm) //.
    by rewrite take_drop.
  Qed.

  (** ** The nodes *)

  Lemma ltype_obown_slice_rfns {iv: bool} {o bk 𝔄} (lt: lty 𝔄) m es tπ d g tid l :
    ltype_obownb bk o false false iv (SliceLty lt) m (lty_pat (SliceLty lt)) (inr es) tπ d g tid l ⊣⊢
    ∃ tπs, ⌜∀ π, tπ π = elems_tree tπs π⌝ ∗
      [∗ list] j ↦ e; tπ' ∈ es; tπs, ltype_obownb bk true false false iv lt m (lty_pat lt) e tπ' d g tid
        (l +ₗ (j * syn_bsize 𝔄)%nat).
  Proof. cbn [ltype_obownb lty_pat]. by rewrite /slice_bnode /elems_bnode /pat_nth /=. Qed.

  Lemma slice_split_rfn_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) px m E ζm ζm' ys q tπ d g tid l :
    px_ok px ∧ px_len px (length ys) ≤ length ys →
    blk_split_rel q (px_len px (length ys)) ζm ζm' →
    ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm q) tπ d g tid l ={E}=∗
    ⌜True⌝ ∗ ltype_obownb bk false false false iv (ConcatLty (SliceLty lt) (SliceLty lt) px) m
      (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px))
      (lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm' q) tπ d g tid l.
  Proof.
    intros [? Hk] Hr. rewrite ltype_obown_concat_sshape //. set k := px_len px (length ys).
    cbn [lty_rfn]. rewrite (imap_split_take _ _ ζm) // (imap_split_drop _ _ ζm) //.
    set es := imap (λ j x, lty_rfn lt x ζm (fcode j ++ q)) ys.
    have Hes : length es = length ys by rewrite length_imap.
    rewrite !ltype_obown_slice_rfns.
    iIntros "(%tπs & %Ht & B)". iDestruct (big_sepL2_length with "B") as %Hl.
    rewrite (big_sepL2_take_drop_stride (λ e tπ' l', ltype_obownb bk true false false iv lt m
      (lty_pat lt) e tπ' d g tid l') es tπs k); [|lia|done].
    iDestruct "B" as "[A B]". iModIntro. iSplit; [done|]. iSplit; [done|].
    iExists (elems_tree (take k tπs)), (elems_tree (drop k tπs)).
    iSplit; [iPureIntro; intros π; by rewrite Ht /elems_tree -bt_concat_app -fmap_app take_drop|].
    iSplitL "A"; iExists _; by iFrame.
  Qed.

  Lemma pat_concat_elem_sub {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px)) ⊆ pat_blk_lfts (lty_pat (SliceLty lt)) ∧
    pat_okeys (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px)) ⊆ pat_okeys (lty_pat (SliceLty lt)).
  Proof. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r. set_solver. Qed.

  Lemma pat_slice_concat_sub {𝔄} (lt: lty 𝔄) px :
    pat_blk_lfts (lty_pat (SliceLty lt)) ⊆ pat_blk_lfts (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px)) ∧
    pat_okeys (lty_pat (SliceLty lt)) ⊆ pat_okeys (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px)).
  Proof. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r. set_solver. Qed.

  Lemma slice_join_rfn_bconv {iv: bool} {bk 𝔄} (lt: lty 𝔄) px m E ζm ζm' ys q tπ d g tid l :
    blk_split_rel q (px_len px (length ys)) ζm' ζm →
    ltype_obownb bk false false false iv (ConcatLty (SliceLty lt) (SliceLty lt) px) m
      (lty_pat (ConcatLty (SliceLty lt) (SliceLty lt) px))
      (lty_rfn (ConcatLty (SliceLty lt) (SliceLty lt) px) ys ζm q) tπ d g tid l ={E}=∗
    ⌜px_ok px⌝ ∗ ltype_obownb bk false false false iv (SliceLty lt) m (lty_pat (SliceLty lt))
      (lty_rfn (SliceLty lt) ys ζm' q) tπ d g tid l.
  Proof.
    intros Hr. rewrite ltype_obown_concat_sshape //. set k := px_len px (length ys).
    cbn [lty_rfn]. rewrite (imap_split_take _ _ ζm') // (imap_split_drop _ _ ζm') //.
    set es := imap (λ j x, lty_rfn lt x ζm' (fcode j ++ q)) ys.
    have Hes : length es = length ys by rewrite length_imap.
    rewrite !ltype_obown_slice_rfns.
    iIntros "([% %Hk] & %tπ1 & %tπ2 & %Ht & (%tπs1 & %Ht1 & A) & (%tπs2 & %Ht2 & B)) !>".
    iSplit; [done|].
    iDestruct (big_sepL2_length with "A") as %Hl1. iDestruct (big_sepL2_length with "B") as %Hl2.
    rewrite length_take_le in Hl1; [|lia]. rewrite length_drop in Hl2.
    iExists (tπs1 ++ tπs2). iSplit.
    { iPureIntro. intros π. by rewrite Ht Ht1 Ht2 /elems_tree fmap_app bt_concat_app. }
    rewrite (big_sepL2_take_drop_stride (λ e tπ' l', ltype_obownb bk true false false iv lt m
      (lty_pat lt) e tπ' d g tid l') es (tπs1 ++ tπs2) k); [|lia|rewrite length_app; lia].
    rewrite take_app_length'; [|lia]. rewrite drop_app_length'; [|lia]. iFrame.
  Qed.

  (** The refinement of the split slice place at the hole of concatenation steps [Ks], at the
      re-keyed map, is that of the whole. *)
  Lemma lty_rfn_split_rel_plug {𝔄 𝔅} (Ks: pctx (sliceₛ 𝔄) 𝔅) (lt: lty 𝔄) px xs ζm ζm' q :
    blk_split_rel (pctx_path Ks q) (px_len px (length (pctx_get Ks xs))) ζm ζm' →
    lty_rfn (pctx_plug Ks (ConcatLty (SliceLty lt) (SliceLty lt) px)) xs ζm' q =
      lty_rfn (pctx_plug Ks (SliceLty lt)) xs ζm q.
  Proof.
    intros Hr. rewrite !lty_rfn_plug (lty_rfn_split_rel _ _ _ ζm) //.
    apply pctx_rfn_blk_irrel=> t Ht. by apply (proj1 Hr).
  Qed.

  (** The maps of [blk_split_rel] at the path of the hole of [Ks] agree outside the paths below
      [q]. *)
  Lemma blk_split_rel_out {𝔄 𝔅} (Ks: pctx (sliceₛ 𝔄) 𝔅) k ζm ζm' q t :
    blk_split_rel (pctx_path Ks q) k ζm ζm' → (∀ s, t ≠ s ++ q) →
    blk_lookup_opt ζm' t = blk_lookup_opt ζm t.
  Proof.
    intros Hr Ht. apply (proj1 Hr). intros s Hs. apply (Ht (s ++ pctx_path Ks [])).
    by rewrite Hs pctx_path_app app_assoc.
  Qed.

  (** A conversion of the sub-slice at the hole of [Ks] at byte trees, keeping the tree, to a
      refinement at a new blocking map that agrees with the old one outside the paths below the
      hole. *)
  Lemma concats_bconvF {iv: bool} {bk 𝔅 𝔄} (Ks: pctx 𝔅 𝔄) (lt lt': lty 𝔅) (P: ~~𝔅 → Prop) (R: Prop) m E ζm ζm' Qh :
    pctx_concats Ks → lty_sshape lt → lty_sshape lt' →
    (∀ ys tπ d g tid l, P ys →
      ltype_obownb bk false false false iv lt m (lty_pat lt) (lty_rfn lt ys ζm Qh) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv lt' m (lty_pat lt') (lty_rfn lt' ys ζm' Qh) tπ d g tid l) →
    ∀ xs q tπ d g tid l, pctx_path Ks q = Qh →
      (∀ t, (∀ s, t ++ q ≠ s ++ Qh) → blk_lookup_opt ζm (t ++ q) = blk_lookup_opt ζm' (t ++ q)) →
      P (pctx_get Ks xs) →
      ltype_obownb bk false false false iv (pctx_plug Ks lt) m (lty_pat (pctx_plug Ks lt))
        (lty_rfn (pctx_plug Ks lt) xs ζm q) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb bk false false false iv (pctx_plug Ks lt') m (lty_pat (pctx_plug Ks lt'))
        (lty_rfn (pctx_plug Ks lt') xs ζm' q) tπ d g tid l.
  Proof.
    intros HS Hs Hs' Hc. induction Ks; simpl in HS; try done; intros xs q tπ d g tid lc HQ Hm HP.
    - simpl in HQ. subst. by apply Hc.
    - destruct HS as [Hr HS]. cbn [pctx_plug lty_pat]. simpl in HQ.
      rewrite !ltype_obown_concat_sshape //; try by apply lty_sshape_concats.
      rewrite -(lty_rfn_blk_irrel_other r _ ζm ζm' q (pctx_path Ks []) 0 1); [|done|].
      2: { intros t Ht0. apply Hm=> s Heq. apply (Ht0 s). by rewrite Heq -HQ pctx_path_app. }
      iIntros "($ & %tπ1 & %tπ2 & %Ht & A & B)".
      iMod (IHKs with "A") as "[$ A]"; [done..| |done|].
      { intros t Ht0. rewrite !app_assoc. apply Hm=> s Heq. apply (Ht0 s). by rewrite app_assoc. }
      iModIntro. iExists tπ1, tπ2. by iFrame.
    - destruct HS as [Hl HS]. cbn [pctx_plug lty_pat]. simpl in HQ.
      rewrite !ltype_obown_concat_sshape //; try by apply lty_sshape_concats.
      rewrite -(lty_rfn_blk_irrel_other l _ ζm ζm' q (pctx_path Ks []) 1 0); [|done|].
      2: { intros t Ht0. apply Hm=> s Heq. apply (Ht0 s). by rewrite Heq -HQ pctx_path_app. }
      iIntros "($ & %tπ1 & %tπ2 & %Ht & B & A)".
      iMod (IHKs with "A") as "[$ A]"; [done..| |done|].
      { intros t Ht0. rewrite !app_assoc. apply Hm=> s Heq. apply (Ht0 s). by rewrite app_assoc. }
      iModIntro. iExists tπ1, tπ2. by iFrame.
  Qed.

  (** ** The rules *)

  (** The split of a uniform slice place whose elements may have blocked leaves or receipts, at
      the hole of concatenation steps [Ks] at a slice-typed hole (the referent of a unique borrow
      of a slice, the pointee of a box of a slice): the second part holds the receipts of the
      columns again, minted by the [Skip]s of the rule, and the blocking map is re-keyed at the
      path of the sub-slice ([blk_split_rel]). The elements have blocked leaves only below no
      shared reference. *)
  Lemma ghost_vplace_slice_split_blk_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i →
          ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (Z.to_nat i) a.2 ζm' → post -[(a.1, ζm')] mask π)).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (split_key Qh (px_len (VariableLength pi) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm)
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y _ _ xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks y)) True
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. apply Hpost; [done|].
      rewrite /G (px_len_var _ _ 0) Hl. apply blk_split_rel_split.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_concat_elem_sub lte (VariableLength pi)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros xl [Hok _]. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)].
    - intros xl y ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
    - intros y ζm t Ht. exact (blk_split_rel_out Ks _ ζm _ _ t (blk_split_rel_split _ _ ζm) Ht).
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_concat_elem_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
        * iIntros (xl [Hok Hl] E' ζm ys q tπ d g tid l Hy) "_ H".
          iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) True _ _ ζm _ (pctx_path Ks q) with "H");
            [done| |done| |done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
             split; [done|]. by rewrite (px_len_var _ _ 0) Hl.
          -- intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl [Hok Hl] bk E' m ζm y q tπ d g tid l _ Hy _ _) "_ H".
        iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) True _ _ ζm _ (pctx_path Ks q) with "H");
          [done| |done| |done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
          split; [done|]. by rewrite (px_len_var _ _ 0) Hl.
        * intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_split_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i →
          ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (Z.to_nat i) a.2 ζm' → post -[(a.1, ζm')] mask π)).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_split_blk_path. Qed.

  Lemma ghost_vplace_slice_split_blk_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) k a.2 ζm' → post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (split_key Qh (px_len (ConstLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm) (λ _, True)
      (λ y _ _ _, k ≤ length (pctx_get Ks y)) True (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. intros _. apply Hpost. apply blk_split_rel_split.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_concat_elem_sub lte (ConstLength k)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      by apply lty_wfg_slice_split_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
    - intros y ζm t Ht. exact (blk_split_rel_out Ks _ ζm _ _ t (blk_split_rel_split _ _ ζm) Ht).
    - by iIntros.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_concat_elem_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
        * iIntros (xl _ E' ζm ys q tπ d g tid l Hy) "_ H".
          iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) True _ _ ζm _ (pctx_path Ks q) with "H"); [done| |done| |done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H". by iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
          -- intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l _ Hy _ _) "_ H".
        iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) True _ _ ζm _ (pctx_path Ks q) with "H"); [done| |done| |done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H". by iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
        * intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_split_blk_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) k a.2 ζm' → post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_split_blk_const. Qed.

  (** The split at [EndLength k] (the last [k] elements as the second part), at a position
      with the metadata of the slice. *)
  Lemma ghost_vplace_slice_split_blk_end {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (length (pctx_get Ks (pctx_get K a.1)) - k) a.2 ζm' →
          post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' Hc Hh HKs Hm Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (split_key Qh (px_len (EndLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm) (λ _, True)
      (λ y _ _ _, k ≤ length (pctx_get Ks y)) True (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. intros _. apply Hpost.
      rewrite /G px_len_end //. apply blk_split_rel_split.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_concat_elem_sub lte (EndLength k)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. rewrite /lty_wf_to /lty_wf_at /lt /lt'=> Hw.
      eapply (lty_wfg_plug_change Ks _ (SliceLty lte)); [done|exact Hw|].
      apply lty_wfg_slice_split_end_elem; [by rewrite pctx_concats_meta|exact (lty_wfg_plug Ks _ _ Hw)].
    - intros xl y ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
    - intros y ζm t Ht. exact (blk_split_rel_out Ks _ ζm _ _ t (blk_split_rel_split _ _ ζm) Ht).
    - by iIntros.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_concat_elem_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. apply lty_rfn_split_rel_plug, blk_split_rel_split.
        * iIntros (xl _ E' ζm ys q tπ d g tid l Hy) "_ H".
          iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) True _ _ ζm _ (pctx_path Ks q) with "H");
            [done| |done| |done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
             split; [done|]. rewrite px_len_end //. lia.
          -- intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l _ Hy _ _) "_ H".
        iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) True _ _ ζm _ (pctx_path Ks q) with "H");
          [done| |done| |done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
          split; [done|]. rewrite px_len_end //. lia.
        * intros t Ht. symmetry. apply (proj1 (blk_split_rel_split _ _ ζm)). exact Ht.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_split_blk_end_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks → wp_meta (pctx_pos K) = true →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (pctx_get K a.1)) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (length (pctx_get Ks (pctx_get K a.1)) - k) a.2 ζm' →
          post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_split_blk_end. Qed.

  (** The join of a split uniform slice place whose elements may have blocked leaves or
      receipts, at the hole of concatenation steps [Ks]: the blocking map is re-keyed back
      ([blk_split_rel] of the new map and the old one). *)
  Lemma ghost_vplace_slice_join_blk_path {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (px_len (VariableLength pi) 0) ζm' a.2 →
        post -[(a.1, ζm'); Z.of_nat (px_len (VariableLength pi) 0)] mask π).
  Proof.
    intros lt lt' Hh HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (join_key Qh (px_len (VariableLength pi) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[] +[pi ◁ᵥ int_ty usize]
      -[Z.of_nat (px_len (VariableLength pi) 0)] (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm)
      (λ _, True) (λ _ _ _ _, True) (px_ok (VariableLength pi)) 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _. apply Hpost.
      rewrite /G (px_len_var _ _ 0). apply blk_split_rel_join.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_concat_sub lte (VariableLength pi)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_join_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
    - intros y ζm t Ht. symmetry. exact (blk_split_rel_out Ks _ _ ζm _ t (blk_split_rel_join _ _ ζm) Ht).
    - by iIntros.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_slice_concat_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _) "_ H".
          iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) (px_ok (VariableLength pi)) _ _ ζm _ (pctx_path Ks q) with "H");
            [done| |done| |done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_join_rfn_bconv with "H"). apply blk_split_rel_join.
          -- intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l _ _ _ _) "_ H".
        iApply (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) (px_ok (VariableLength pi)) _ _ ζm _ (pctx_path Ks q) with "H");
          [done| |done| |done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H". iApply (slice_join_rfn_bconv with "H"). apply blk_split_rel_join.
        * intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
    - intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
      rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
      iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done].
  Qed.

  Lemma type_vplace_slice_join_blk_path_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) pi :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) (px_len (VariableLength pi) 0) ζm' a.2 →
        post -[(a.1, ζm'); Z.of_nat (px_len (VariableLength pi) 0)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_blk_path. Qed.

  Lemma ghost_vplace_slice_join_blk_const {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) k ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' Hh HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (join_key Qh (px_len (ConstLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm) (λ _, True) (λ _ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _. apply Hpost. apply blk_split_rel_join.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_concat_sub lte (ConstLength k)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_join_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
    - intros y ζm t Ht. symmetry. exact (blk_split_rel_out Ks _ _ ζm _ t (blk_split_rel_join _ _ ζm) Ht).
    - by iIntros.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_slice_concat_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _) "_ H".
          iMod (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) True _ _ ζm _ (pctx_path Ks q) with "H") as "[_ $]"; [done| |done| |done|done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H".
             iMod (slice_join_rfn_bconv with "H") as "[_ $]"; [apply blk_split_rel_join|done].
          -- intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l _ _ _ _) "_ H".
        iMod (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) True _ _ ζm _ (pctx_path Ks q) with "H") as "[_ $]"; [done| |done| |done|done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H".
          iMod (slice_join_rfn_bconv with "H") as "[_ $]"; [apply blk_split_rel_join|done].
        * intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_join_blk_const_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K)) k ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_blk_const. Qed.

  (** The join at [EndLength k]. *)
  Lemma ghost_vplace_slice_join_blk_end {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K))
        (px_len (EndLength k) (length (pctx_get Ks (pctx_get K a.1)))) ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' Hh HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (join_key Qh (px_len (EndLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmF E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks y) (pctx_path Ks q) ζm) (λ _, True) (λ _ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _. apply Hpost. apply blk_split_rel_join.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_concat_sub lte (EndLength k)).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'.
      apply lty_wfg_slice_join_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
    - intros y ζm t Ht. symmetry. exact (blk_split_rel_out Ks _ _ ζm _ t (blk_split_rel_join _ _ ζm) Ht).
    - by iIntros.
    - split.
      + intros κ Hu. apply uniq_hole_conv_slice_rfnmF;
          [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'| | |].
        * rewrite !lty_pat_plug. apply pat_blk_lfts_plug_mono, pat_slice_concat_sub.
        * intros xl xs ζm q _ _. apply rfn_conv_eq. symmetry. apply lty_rfn_split_rel_plug, blk_split_rel_join.
        * iIntros (xl _ E' ζm ys q tπ d g tid l _) "_ H".
          iMod (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks ys) True _ _ ζm _ (pctx_path Ks q) with "H") as "[_ $]"; [done| |done| |done|done].
          -- iIntros (ys' tπ' d' g' tid' l' ->) "H".
             iMod (slice_join_rfn_bconv with "H") as "[_ $]"; [apply blk_split_rel_join|done].
          -- intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
      + intros Hu. split_and!; [by apply lty_sshape_fatb, lty_sshape_concats..|by intros Hs; rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs|].
        iIntros (xl _ bk E' m ζm y q tπ d g tid l _ _ _ _) "_ H".
        iMod (concats_bconvF Ks _ _ (λ ys', ys' = pctx_get Ks y) True _ _ ζm _ (pctx_path Ks q) with "H") as "[_ $]"; [done| |done| |done|done].
        * iIntros (ys' tπ' d' g' tid' l' ->) "H".
          iMod (slice_join_rfn_bconv with "H") as "[_ $]"; [apply blk_split_rel_join|done].
        * intros t Ht. apply (proj1 (blk_split_rel_join _ _ ζm)). exact Ht.
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_join_blk_end_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (EndLength k)) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    pctx_hnsl K → pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, ∀ ζm', blk_split_rel (pctx_path Ks (pctx_vpath K))
        (px_len (EndLength k) (length (pctx_get Ks (pctx_get K a.1)))) ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_slice_join_blk_end. Qed.

  (** ** Sub-slices as arrays *)

  Lemma pat_array_elem_sub {𝔄} (lt: lty 𝔄) k :
    pat_blk_lfts (lty_pat (ArrayLty k lt)) ⊆ pat_blk_lfts (lty_pat (SliceLty lt)) ∧
    pat_okeys (lty_pat (ArrayLty k lt)) ⊆ pat_okeys (lty_pat (SliceLty lt)).
  Proof.
    cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !fmap_replicate.
    split; induction k as [|k IH]; simpl; set_solver.
  Qed.

  Lemma pat_slice_array_sub {𝔄} (lt: lty 𝔄) k :
    0 < k →
    pat_blk_lfts (lty_pat (SliceLty lt)) ⊆ pat_blk_lfts (lty_pat (ArrayLty k lt)) ∧
    pat_okeys (lty_pat (SliceLty lt)) ⊆ pat_okeys (lty_pat (ArrayLty k lt)).
  Proof.
    intros Hk. cbn [lty_pat]. rewrite !pat_blk_lfts_struct !pat_okeys_struct /= !app_nil_r !fmap_replicate.
    destruct k as [|k]; [lia|]. simpl. set_solver.
  Qed.

  (** A sub-slice of known length [k] of a uniform slice place whose elements may have blocked
      leaves or receipts, as the array place of its elements: the array holds the receipts of
      each element ([k] batches of the element's receipts), minted by the [Skip]s of the rule.
      The refinements agree at the length of the array (element [j] at [fcode j ++ q] in both),
      so the blocking map does not change. *)
  Lemma ghost_vplace_slice_subslice_to_array_blk {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ArrayLty k lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hh HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnm E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, length (pctx_get Ks y) = k) True (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_array_elem_sub lte k).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. apply lty_wfg_slice_to_array_elem.
    - intros xl y ζm q _ Hy. apply rfn_conv_eq. rewrite /lt /lt' !lty_rfn_plug. by rewrite lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats_rfnm K Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|apply pat_array_elem_sub| | |].
      + intros Hu Hs. by rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs.
      + intros _ ys ζm q _ Hy. apply rfn_conv_eq. by rewrite !lty_rfn_plug lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_subslice_to_array_blk_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (SliceLty lte) in
    let lt' := pctx_plug Ks (ArrayLty k lte) in
    lty_colok false lte = true → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_subslice_to_array_blk. Qed.

  (** The array place of [k > 0] elements of a uniform slice place whose elements may have
      blocked leaves or receipts, back as the sub-slice: the slice holds one batch per column,
      minted by the [Skip]s of the rule. *)
  Lemma ghost_vplace_slice_array_to_subslice_blk {𝔄 𝔅} `{!Sized 𝔄} E L p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → 0 < k → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hk0 Hh HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnm E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, length (pctx_get Ks y) = k) True (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - by apply lty_fold_plug_eq'.
    - rewrite /lt /lt' !lty_num_receipts_plug. destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->].
      cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_array_sub lte k Hk0).
      apply lty_blk_ok_plug_sub; [by apply (pctx_concats_noshr Ks)|done|done].
    - done.
    - intros ? ?. apply lty_wf_to_all=> s. apply lty_wfg_concats_conv; [done|]. intros s'. by apply lty_wfg_array_to_slice_elem.
    - intros xl y ζm q _ Hy. apply rfn_conv_eq. rewrite /lt /lt' !lty_rfn_plug. by rewrite lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_concats_rfnm K Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply pat_slice_array_sub| | |].
      + intros Hu Hs. by rewrite (pctx_xseen_slice_hole K Hfat Hu) in Hs.
      + intros _ ys ζm q _ Hy. apply rfn_conv_eq. symmetry. by rewrite !lty_rfn_plug lty_rfn_array_slice_elem.
      + intros xl _ ? ? E' ? ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_slice_array_to_subslice_blk_instr {𝔄 𝔅} `{!Sized 𝔄} E L I p
      (K: pctx (sliceₛ 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (lte: lty 𝔄) k :
    let lt := pctx_plug Ks (ArrayLty k lte) in
    let lt' := pctx_plug Ks (SliceLty lte) in
    lty_colok false lte = true → 0 < k → pctx_hnsl K → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (pctx_get K a.1)) = k ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_slice_array_to_subslice_blk. Qed.
  (** ** At the slice place of an array *)

  (** As [vhole_conv_asslice_rfnI], to a refinement at a new blocking map [G ys Qh ζm] (at the
      values [ys] and the path [Qh] of the sub-slice at the hole of [Ks]) that agrees with the
      old one outside the paths below [Qh]. *)
  Lemma vhole_conv_asslice_rfnFI {𝔅 𝔄 ℭl} n `{!ArrayLen n} (K: pctx (arrayₛ n 𝔄) 𝔅) (aty: type 𝔄)
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (X X': lty (sliceₛ 𝔄)) (G: list (~~𝔄) → lpath → blk_map → blk_map)
      (Q: plist (~~) ℭl → Prop) (P: list (~~𝔄) → plist (~~) ℭl → Prop) (R: Prop) :
    pctx_concats Ks → lty_sshape X → lty_sshape X' → lty_fold X' = lty_fold X →
    (pctx_uend K = None → pctx_vfat K = true ∧ pctx_xseen K = false) →
    (∀ ys Qh ζm t, (∀ s, t ≠ s ++ Qh) → blk_lookup_opt (G ys Qh ζm) t = blk_lookup_opt ζm t) →
    (∀ xl y ζm q, Q xl → P (pctx_get Ks (array_to_list y)) xl →
      rfn_conv (lty_rfn (AsSliceLty n aty (pctx_plug Ks X)) y ζm q)
        (lty_rfn (AsSliceLty n aty (pctx_plug Ks X')) y
          (G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm) q)) →
    (∀ xl, Q xl → ∀ (iv: bool) E m ζm ys Qh tπ d g tid l, P ys xl →
      ltype_obownb [] false false false iv X m (lty_pat X) (lty_rfn X ys ζm Qh) tπ d g tid l ={E}=∗
      ⌜R⌝ ∗ ltype_obownb [] false false false iv X' m (lty_pat X') (lty_rfn X' ys (G ys Qh ζm) Qh) tπ d g tid l) →
    vhole_convmFI K (AsSliceLty n aty (pctx_plug Ks X)) (AsSliceLty n aty (pctx_plug Ks X'))
      (λ y q ζm, G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm) Q
      (λ y _ _ xl, P (pctx_get Ks (array_to_list y)) xl) R.
  Proof.
    intros HKs HX HX' Hf Hpos HG Hr Hc.
    have Hm : ∀ (ys: list (~~𝔄)) q ζm t, (∀ s, t ++ fcode 0 ++ q ≠ s ++ pctx_path Ks (fcode 0 ++ q)) →
      blk_lookup_opt ζm (t ++ fcode 0 ++ q) =
      blk_lookup_opt (G ys (pctx_path Ks (fcode 0 ++ q)) ζm) (t ++ fcode 0 ++ q).
    { intros ys q ζm t Ht. symmetry. by apply HG. }
    split.
    - intros κ _. apply uniq_hole_conv_asslice_rfnmFI;
        [by apply lty_sshape_concats|by apply lty_sshape_concats|by apply lty_fold_plug_eq'|done|].
      iIntros (xl HQ E ζm y q tπ d g tid l HP) "_ H".
      iApply (concats_bconvF Ks X X' (λ ys, ys = pctx_get Ks (array_to_list y) ∧ P ys xl) R 0 E ζm
        (G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm) (pctx_path Ks (fcode 0 ++ q))
        HKs HX HX' with "H"); [|done|apply Hm|done].
      iIntros (ys tπ' d' g' tid' l' [-> HPy]) "H". by iApply (Hc xl HQ false E 0 with "H").
    - intros Hu. destruct (Hpos Hu) as [Hv Hx].
      split_and!; [done|done|by intros Hs; rewrite Hx in Hs|].
      iIntros (xl HQ bk E m ζm y q tπ d g tid l Hbk HP _ _) "_ H".
      have -> : bk = [] by apply Hbk; rewrite Hv.
      rewrite !ltype_obown_asslice_sshape; try by apply lty_sshape_concats.
      iDestruct "H" as "[H $]".
      iApply (concats_bconvF Ks X X' (λ ys, ys = pctx_get Ks (array_to_list y) ∧ P ys xl) R m E ζm
        (G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm) (pctx_path Ks (fcode 0 ++ q))
        HKs HX HX' with "H"); [|done|apply Hm|done].
      iIntros (ys tπ' d' g' tid' l' [-> HPy]) "H". by iApply (Hc xl HQ _ E m with "H").
  Qed.

  (** The split of the slice place of an array whose elements may have blocked leaves or
      receipts, at the hole of concatenation steps [Ks] (at the whole referent of a unique
      borrow of the array or at the tail of its allocation), as
      [ghost_vplace_slice_split_blk_path]; the path of the slice place is below [fcode 0] of
      the array. *)
  Lemma ghost_vplace_asslice_split_blk_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[pi ◁ᵥ int_ty usize] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i →
          ∀ ζm', blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) (Z.to_nat i) a.2 ζm' →
            post -[(a.1, ζm')] mask π)).
  Proof.
    intros lt lt' Hc HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (split_key Qh (px_len (VariableLength pi) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmFI E L p K lt lt' +[pi ◁ᵥ int_ty usize] +[] -[]
      (λ y q ζm, G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm)
      (λ xl, px_ok (VariableLength pi) ∧ px_len (VariableLength pi) 0 = Z.to_nat (phd xl))
      (λ y _ _ xl, Z.to_nat (phd xl) ≤ length (pctx_get Ks (array_to_list y))) True
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a [i []]] mask π [Hi Hpost]. split; [done|]. intros [_ Hl]. apply Hpost; [done|].
      rewrite /G (px_len_var _ _ 0) Hl. apply blk_split_rel_split.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_concat_elem_sub lte (VariableLength pi)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros xl [Hok _]. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. apply lty_wfg_slice_split_elem; [done|exact (px_ok_closed _ Hok)].
    - intros xl y ζm q _ _. apply rfn_conv_eq.
      apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_split.
    - intros y ζm t Ht. exact (blk_split_rel_out (PAsSlice n aty Ks) _ ζm _ _ t (blk_split_rel_split _ _ ζm) Ht).
    - iIntros (tid [i []]) "[Ti _]". iDestruct (tctx_val_elim with "Ti") as (v Hpv w d [-> Hw]) "_".
      apply int_ty_val_inv in Hw as [-> Hr]. iPureIntro. split; [by exists i|].
      by rewrite /px_len Hpv.
    - apply (vhole_conv_asslice_rfnFI n K aty Ks _ _ G _
        (λ ys (xl: plist (~~) [intₛ usize]), Z.to_nat (phd xl) ≤ length ys));
        [done|done|done|done|by apply asslice_blk_pos| | |].
      + intros ys Qh ζm t Ht. exact (proj1 (blk_split_rel_split Qh _ ζm) t Ht).
      + intros xl y ζm q _ _. apply rfn_conv_eq.
        apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_split.
      + intros xl [Hok Hl] iv E' m ζm ys Qh tπ d g tid l Hy. iIntros "H".
        iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
        split; [done|]. by rewrite (px_len_var _ _ 0) Hl.
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_split_blk_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt; pi ◁ᵥ int_ty usize]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a; i], λ mask π,
        Z.to_nat i ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        (px_len (VariableLength pi) 0 = Z.to_nat i →
          ∀ ζm', blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) (Z.to_nat i) a.2 ζm' →
            post -[(a.1, ζm')] mask π)).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_split_blk_path. Qed.

  Lemma ghost_vplace_asslice_split_blk_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) k a.2 ζm' → post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' Hc HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (split_key Qh (px_len (ConstLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmFI E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm) (λ _, True)
      (λ y _ _ _, k ≤ length (pctx_get Ks (array_to_list y))) True (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. intros _. apply Hpost. apply blk_split_rel_split.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_concat_elem_sub lte (ConstLength k)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. by apply lty_wfg_slice_split_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq.
      apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_split.
    - intros y ζm t Ht. exact (blk_split_rel_out (PAsSlice n aty Ks) _ ζm _ _ t (blk_split_rel_split _ _ ζm) Ht).
    - by iIntros.
    - apply (vhole_conv_asslice_rfnFI n K aty Ks _ _ G _ (λ ys (_: plist (~~) []), k ≤ length ys));
        [done|done|done|done|by apply asslice_blk_pos| | |].
      + intros ys Qh ζm t Ht. exact (proj1 (blk_split_rel_split Qh _ ζm) t Ht).
      + intros xl y ζm q _ _. apply rfn_conv_eq.
        apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_split.
      + intros xl _ iv E' m ζm ys Qh tπ d g tid l Hy. iIntros "H".
        by iApply (slice_split_rfn_bconv with "H"); [|apply blk_split_rel_split].
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_split_blk_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, k ≤ length (pctx_get Ks (array_to_list (pctx_get K a.1))) ∧
        ∀ ζm', blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) k a.2 ζm' → post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_split_blk_const. Qed.

  (** The join of a split slice place of an array whose elements may have blocked leaves or
      receipts, as [ghost_vplace_slice_join_blk_path]. *)
  Lemma ghost_vplace_asslice_join_blk_path {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[pi ◁ᵥ int_ty usize] 2
      (λ post '-[a], λ mask π, ∀ ζm',
        blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) (px_len (VariableLength pi) 0) ζm' a.2 →
        post -[(a.1, ζm'); Z.of_nat (px_len (VariableLength pi) 0)] mask π).
  Proof.
    intros lt lt' HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (join_key Qh (px_len (VariableLength pi) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmFI E L p K lt lt' +[] +[pi ◁ᵥ int_ty usize]
      -[Z.of_nat (px_len (VariableLength pi) 0)]
      (λ y q ζm, G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm)
      (λ _, True) (λ _ _ _ _, True) (px_ok (VariableLength pi)) 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _. apply Hpost.
      rewrite /G (px_len_var _ _ 0). apply blk_split_rel_join.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_concat_sub lte (VariableLength pi)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. apply lty_wfg_slice_join_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. symmetry.
      apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_join.
    - intros y ζm t Ht. symmetry.
      exact (blk_split_rel_out (PAsSlice n aty Ks) _ _ ζm _ t (blk_split_rel_join _ _ ζm) Ht).
    - by iIntros.
    - apply (vhole_conv_asslice_rfnFI n K aty Ks _ _ G _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply asslice_blk_pos| | |].
      + intros ys Qh ζm t Ht. symmetry. exact (proj1 (blk_split_rel_join Qh _ ζm) t Ht).
      + intros xl y ζm q _ _. apply rfn_conv_eq. symmetry.
        apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_join.
      + intros xl _ iv E' m ζm ys Qh tπ d g tid l _. iIntros "H".
        iApply (slice_join_rfn_bconv with "H"). apply blk_split_rel_join.
    - intros (z & Hpz & Hr) tid D. iIntros "⧖". iSplit; [|done].
      rewrite /px_len Hpz Z2Nat.id; [|by destruct Hr].
      iApply (tctx_val_intro with "⧖ []"); [done|by apply int_ty_val|done].
  Qed.

  Lemma type_vplace_asslice_join_blk_path_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) pi :
    let lt := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (VariableLength pi))) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'; pi ◁ᵥ int_ty usize])
      (λ post '-[a], λ mask π, ∀ ζm',
        blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) (px_len (VariableLength pi) 0) ζm' a.2 →
        post -[(a.1, ζm'); Z.of_nat (px_len (VariableLength pi) 0)] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_join_blk_path. Qed.

  Lemma ghost_vplace_asslice_join_blk_const {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[a], λ mask π, ∀ ζm',
        blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) k ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof.
    intros lt lt' HKs Hfat Alv.
    set G := λ (ys: list (~~𝔄)) Qh ζm, blk_rekey (join_key Qh (px_len (ConstLength k) (length ys))) ζm.
    eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmFI E L p K lt lt' +[] +[] -[]
      (λ y q ζm, G (pctx_get Ks (array_to_list y)) (pctx_path Ks (fcode 0 ++ q)) ζm)
      (λ _, True) (λ _ _ _ _, True) True 0)].
    - intros post [a []] mask π Hpost. split; [done|]. intros _. apply Hpost. apply blk_split_rel_join.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_concat_sub lte (ConstLength k)).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. apply lty_wfg_slice_join_elem.
    - intros xl y ζm q _ _. apply rfn_conv_eq. symmetry.
      apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_join.
    - intros y ζm t Ht. symmetry.
      exact (blk_split_rel_out (PAsSlice n aty Ks) _ _ ζm _ t (blk_split_rel_join _ _ ζm) Ht).
    - by iIntros.
    - apply (vhole_conv_asslice_rfnFI n K aty Ks _ _ G _ (λ _ (_: plist (~~) []), True));
        [done|done|done|done|by apply asslice_blk_pos| | |].
      + intros ys Qh ζm t Ht. symmetry. exact (proj1 (blk_split_rel_join Qh _ ζm) t Ht).
      + intros xl y ζm q _ _. apply rfn_conv_eq. symmetry.
        apply (lty_rfn_split_rel_plug (PAsSlice n aty Ks)), blk_split_rel_join.
      + intros xl _ iv E' m ζm ys Qh tπ d g tid l _. iIntros "H".
        iMod (slice_join_rfn_bconv with "H") as "[_ $]"; [apply blk_split_rel_join|done].
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_join_blk_const_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (ConcatLty (SliceLty lte) (SliceLty lte) (ConstLength k))) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    pctx_concats Ks → is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip) (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, ∀ ζm',
        blk_split_rel (pctx_path Ks (fcode 0 ++ pctx_vpath K)) k ζm' a.2 → post -[(a.1, ζm')] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply ghost_vplace_asslice_join_blk_const. Qed.

  (** A sub-slice of known length [k] of the slice place of an array whose elements may have
      blocked leaves or receipts, as the array place of its elements, as
      [ghost_vplace_slice_subslice_to_array_blk]. *)
  Lemma ghost_vplace_asslice_subslice_to_array_blk {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ArrayLty k lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, length (pctx_get Ks (array_to_list y)) = k) True
      (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_array_elem_sub lte k).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. apply lty_wfg_slice_to_array_elem.
    - intros xl y ζm q _ Hy. apply rfn_conv_eq.
      by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice_rfnI n K aty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply asslice_blk_pos| |].
      + intros _ y ζm q _ Hy. apply rfn_conv_eq.
        by rewrite !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_array_slice_elem.
      + intros xl _ iv E' m ζm ys q tπ d g tid l Hy. by apply (slice_to_array_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_subslice_to_array_blk_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (ArrayLty k lte)) in
    lty_colok false lte = true → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (k * lty_num_receipts lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_subslice_to_array_blk. Qed.

  (** The array place of [k > 0] elements of the slice place of an array, back as the
      sub-slice, as [ghost_vplace_slice_array_to_subslice_blk]. *)
  Lemma ghost_vplace_asslice_array_to_subslice_blk {𝔄 𝔅} E L p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (ArrayLty k lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → 0 < k → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[]
      (lty_ncol lte (pctx_vne K) (pctx_vnmm K) + 2)
      (λ post '-[a], λ mask π, length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof.
    intros lt lt' Hc Hk0 HKs Hfat Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change_hole_rfnmI E L p K lt lt' +[] +[] -[] (λ _, True)
      (λ y _ _ _, length (pctx_get Ks (array_to_list y)) = k) True (lty_ncol lte (pctx_vne K) (pctx_vnmm K)))].
    - intros post [a []] mask π [Hk Hpost]. split; [done|]. by intros _.
    - done.
    - done.
    - rewrite /lt /lt'. cbn [lty_num_receipts]. rewrite !lty_num_receipts_plug.
      destruct (pctx_concats_ne Ks (pctx_vne K) (pctx_vnmm K) HKs) as [-> ->]. cbn [lty_num_receipts]. lia.
    - destruct (pat_slice_array_sub lte k Hk0).
      apply (lty_blk_ok_plug_sub E L K (PAsSlice n aty Ks)); [by apply (pctx_concats_noshr Ks)|done|done].
    - by apply pctx_hnsl_nslice.
    - intros ? ?. apply lty_wf_to_all=> s. apply (lty_wfg_concats_conv (PAsSlice n aty Ks)); [done|].
      intros s'. by apply lty_wfg_array_to_slice_elem.
    - intros xl y ζm q _ Hy. apply rfn_conv_eq.
      by rewrite /lt /lt' !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_array_slice_elem.
    - by iIntros.
    - apply (vhole_conv_asslice_rfnI n K aty Ks _ _ _ (λ ys (_: plist (~~) []), length ys = k));
        [done|done|done|done|by apply asslice_blk_pos| |].
      + intros _ y ζm q _ Hy. apply rfn_conv_eq. symmetry.
        by rewrite !(lty_rfn_plug (PAsSlice n aty Ks)) lty_rfn_array_slice_elem.
      + intros xl _ iv E' m ζm ys q tπ d g tid l _. by apply (array_to_slice_bconv false).
    - by iIntros.
  Qed.

  Lemma type_vplace_asslice_array_to_subslice_blk_instr {𝔄 𝔅} E L I p n `{!ArrayLen n}
      (K: pctx (arrayₛ n 𝔄) 𝔅) `{!PctxNoShr K} `{!PctxVRoot K}
      (Ks: pctx (sliceₛ 𝔄) (sliceₛ 𝔄)) (aty: type 𝔄) (lte: lty 𝔄) k :
    let lt := AsSliceLty n aty (pctx_plug Ks (ArrayLty k lte)) in
    let lt' := AsSliceLty n aty (pctx_plug Ks (SliceLty lte)) in
    lty_colok false lte = true → 0 < k → pctx_concats Ks →
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt]
      (skips (lty_ncol lte (pctx_vne K) (pctx_vnmm K)) (Seq Skip Skip))
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[a], λ mask π, length (pctx_get Ks (array_to_list (pctx_get K a.1))) = k ∧ post -[a] mask π).
  Proof. intros. apply typed_instr_of_ghost_skips. by eapply ghost_vplace_asslice_array_to_subslice_blk. Qed.
End slice_split_place.
