(** * The plug law of the masks of regions ([design_docs/exact-bytes.md], §8.3)

  The mask of the prophetic leaves of a region ([prfn_bmask]) with a refinement plugged at the
  hole of a context in the region ([pctx_in_region]) is the mask with another refinement there,
  with the mask of the new refinement at the slot of the hole ([prfn_bmask_plug]), if at each
  field step of an unfolded union the masks of the valid siblings are [None] on the range of
  the field of the hole ([pctx_umsep], given by the rest of the place,
  [pctx_obgownb_umsep]); masks,
  offsets and slots do not depend on the bytes recorded in boxes and unions
  ([pctx_rfn_bset], [pctx_hole_offset_bset]). The pins of a box and of a union are kept by a change
  of the hole that writes bytes ([bpin_write], [upin_write]) or keeps them ([bpin_keep],
  [upin_keep]). In a region at a valid range, the slot of the hole fits at every node and is its
  size ([pctx_hfits_valid]). *)
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lpath bytes_layout bown_obs slice_ty union uniq_util.
Set Default Proof Using "Type".
Implicit Type 𝔄 𝔅 ℭ: syn_type.

(** * Insertions and fills, pointwise *)

Lemma list_inserts_nest {A} s h (Z C B: list A) :
  h + length Z ≤ length C →
  list_inserts s (list_inserts h Z C) B = list_inserts (s + h) Z (list_inserts s C B).
Proof.
  intros Hl. apply list_eq=> j.
  destruct (decide (j < length B)) as [Hj|Hj]; last first.
  { rewrite !lookup_ge_None_2 //; rewrite ?length_inserts; lia. }
  destruct (decide (s ≤ j < s + length C)) as [Hc|Hc].
  - rewrite list_lookup_inserts; [|rewrite length_inserts; lia|done].
    destruct (decide (h ≤ j - s < h + length Z)) as [Hz|Hz].
    + rewrite list_lookup_inserts; [|lia|lia].
      rewrite list_lookup_inserts; [|lia|by rewrite length_inserts]. f_equal. lia.
    + rewrite list_lookup_inserts_out; [|done].
      rewrite list_lookup_inserts_out; [|lia]. rewrite list_lookup_inserts //.
  - rewrite list_lookup_inserts_out; [|rewrite length_inserts; done].
    rewrite list_lookup_inserts_out; [|lia]. rewrite list_lookup_inserts_out //.
Qed.

Lemma list_inserts_full {A} (k l: list A) : length k = length l → list_inserts 0 k l = k.
Proof.
  intros Hl. apply list_eq=> j. destruct (decide (j < length l)).
  - rewrite list_lookup_inserts; [|lia|done]. by rewrite Nat.sub_0_r.
  - rewrite !lookup_ge_None_2 //; rewrite ?length_inserts; lia.
Qed.

(** The first entry of [ins] that covers [p], at [p]. *)
Fixpoint ff_at {A} (ins: list (nat * list A)) (p: nat) : option A :=
  match ins with
  | [] => None
  | e :: ins' => if decide (e.1 ≤ p < e.1 + length e.2) then e.2 !! (p - e.1) else ff_at ins' p
  end.

Lemma fill_fields_lookup {A} (ins: list (nat * list A)) base p :
  fill_fields ins base !! p =
    if decide (p < length base) then (match ff_at ins p with Some v => Some v | None => base !! p end)
    else None.
Proof.
  induction ins as [|[o m] ins IH]; simpl.
  - case_decide; [done|]. apply lookup_ge_None_2. lia.
  - rewrite /fill_fields /= -/(fill_fields _ _). case_decide as Hp.
    + case_decide as Hc; simpl in Hc.
      * rewrite list_lookup_inserts; [|lia|by rewrite length_fill_fields].
        destruct (m !! (p - o)) eqn:E; [done|]. apply lookup_ge_None_1 in E. lia.
      * rewrite list_lookup_inserts_out; [|done]. by rewrite IH.
    + apply lookup_ge_None_2. rewrite length_inserts length_fill_fields. lia.
Qed.

Lemma ff_at_none {A} (ins: list (nat * list A)) p :
  Forall (λ e, ¬ (e.1 ≤ p < e.1 + length e.2)) ins → ff_at ins p = None.
Proof. induction 1 as [|e ins He _ IH]; [done|]. simpl. by rewrite decide_False. Qed.

Lemma ff_at_shift {A} (ins: list (nat * list A)) s p :
  ff_at ((λ e, (s + e.1, e.2)) <$> ins) p = if decide (s ≤ p) then ff_at ins (p - s) else None.
Proof.
  induction ins as [|[o m] ins IH]; simpl; [by case_decide|]. rewrite IH.
  repeat case_decide; try lia; try done. f_equal. lia.
Qed.

Lemma fill_fields_app {A} (ins1 ins2: list (nat * list A)) base :
  fill_fields (ins1 ++ ins2) base = fill_fields ins1 (fill_fields ins2 base).
Proof. by rewrite /fill_fields foldr_app. Qed.

(** Entries within [[0, n1)] over a base that is [None] there: an insertion of their fill. *)
Lemma fill_fields_prefix {A} (ins: list (nat * list (option A))) X n1 :
  Forall (λ e, e.1 + length e.2 ≤ n1) ins →
  (∀ p, p < n1 → p < length X → X !! p = Some None) →
  fill_fields ins X = list_inserts 0 (fill_fields ins (replicate n1 None)) X.
Proof.
  intros Hin HX. apply list_eq=> p. rewrite fill_fields_lookup.
  destruct (decide (p < n1)) as [Hp|Hp].
  - case_decide as HpX.
    + rewrite list_lookup_inserts; [|rewrite length_fill_fields length_replicate; lia|done].
      rewrite Nat.sub_0_r fill_fields_lookup length_replicate decide_True //.
      destruct (ff_at ins p); [done|]. rewrite lookup_replicate_2 //. by apply HX.
    + symmetry. apply lookup_ge_None_2. rewrite length_inserts. lia.
  - rewrite list_lookup_inserts_out; [|rewrite length_fill_fields length_replicate; lia].
    rewrite ff_at_none; [by case_decide; [|symmetry; apply lookup_ge_None_2; lia]|].
    eapply Forall_impl; [done|]. simpl. lia.
Qed.

(** Shifted entries within [[s, s + n2)] over a base that is [None] there. *)
Lemma fill_fields_shift {A} (ins: list (nat * list (option A))) X s n2 :
  Forall (λ e, e.1 + length e.2 ≤ n2) ins →
  (∀ p, s ≤ p < s + n2 → p < length X → X !! p = Some None) →
  fill_fields ((λ e, (s + e.1, e.2)) <$> ins) X =
    list_inserts s (fill_fields ins (replicate n2 None)) X.
Proof.
  intros Hin HX. apply list_eq=> p. rewrite fill_fields_lookup ff_at_shift.
  case_decide as HpX; last first.
  { symmetry. apply lookup_ge_None_2. rewrite length_inserts. lia. }
  destruct (decide (s ≤ p < s + n2)) as [Hp|Hp].
  - rewrite list_lookup_inserts; [|rewrite length_fill_fields length_replicate; lia|done].
    rewrite decide_True; [|lia]. rewrite fill_fields_lookup length_replicate decide_True; [|lia].
    destruct (ff_at ins (p - s)); [done|]. rewrite lookup_replicate_2; [|lia]. by apply HX.
  - rewrite list_lookup_inserts_out; [|rewrite length_fill_fields length_replicate; lia].
    case_decide; [|done]. rewrite ff_at_none //. eapply Forall_impl; [done|]. simpl. lia.
Qed.

(** Entries within [[0, s)] commute with an insertion at [s]. *)
Lemma fill_fields_inserts_comm {A} (ins: list (nat * list A)) s Y X :
  Forall (λ e, e.1 + length e.2 ≤ s) ins →
  fill_fields ins (list_inserts s Y X) = list_inserts s Y (fill_fields ins X).
Proof.
  intros Hin. induction Hin as [|[o m] ins He _ IH]; [done|]. simpl in He.
  rewrite /fill_fields /= -!/(fill_fields _ _) IH. apply list_inserts_comm. lia.
Qed.

(** The fill with the entry [k] replaced. *)
Lemma fill_fields_replace_mid {A} (offsets: list nat) (ma mb: list (list A)) m m' o base :
  offsets !! length ma = Some o → length m' = length m →
  (∀ j o' m'', j < length ma → zip offsets ma !! j = Some (o', m'') →
    o' + length m'' ≤ o ∨ o + length m ≤ o') →
  fill_fields (zip offsets (ma ++ m' :: mb)) base =
    list_inserts o m' (fill_fields (zip offsets (ma ++ m :: mb)) base).
Proof.
  intros Ho Hl Hd.
  have E : zip offsets (ma ++ m' :: mb) = <[length ma := (o, m')]> (zip offsets (ma ++ m :: mb)).
  { apply list_eq=> j. rewrite !lookup_zip_with.
    destruct (decide (j = length ma)) as [->|Hj].
    - rewrite list_lookup_insert; last first.
      { rewrite length_zip_with length_app /=. apply lookup_lt_Some in Ho. lia. }
      rewrite Ho /= list_lookup_middle //.
    - rewrite list_lookup_insert_ne // lookup_zip_with.
      destruct (offsets !! j); [|done]. simpl.
      destruct (decide (j < length ma)).
      + rewrite !lookup_app_l //.
      + rewrite !lookup_app_r; [|lia..]. destruct (j - length ma) as [|j'] eqn:Ej; [lia|done]. }
  rewrite E. apply (fill_fields_replace _ _ o m m').
  - rewrite lookup_zip_with Ho /= list_lookup_middle //.
  - done.
  - intros j o' m'' Hj Hjo. apply (Hd j); [done|].
    rewrite lookup_zip_with in Hjo. rewrite lookup_zip_with. rewrite lookup_app_l in Hjo; [exact Hjo|lia].
Qed.

Lemma fill_fields_self_mid {A} (offsets: list nat) (ma mb: list (list A)) m o base :
  offsets !! length ma = Some o →
  (∀ j o' m'', j < length ma → zip offsets ma !! j = Some (o', m'') →
    o' + length m'' ≤ o ∨ o + length m ≤ o') →
  list_inserts o m (fill_fields (zip offsets (ma ++ m :: mb)) base) =
    fill_fields (zip offsets (ma ++ m :: mb)) base.
Proof. intros. symmetry. by apply fill_fields_replace_mid. Qed.

(** * The masks of slices *)

Definition smask {𝔅} (es: list (prfn 𝔅)) (n: nat) (π: proph_asn) : list (option fbyte) :=
  fill_fields (imap (λ j e, ((j * syn_bsize 𝔅)%nat, prfn_bmask e (syn_bsize 𝔅) π)) es)
    (replicate n None).

Lemma prfn_bmask_slice {𝔅} (es: list (prfn 𝔅)) n π :
  prfn_bmask (𝔄:=sliceₛ 𝔅) (inr es) n π = smask es n π.
Proof. done. Qed.

Lemma smask_entries_in {𝔅} (es: list (prfn 𝔅)) π :
  Forall (λ e, e.1 + length e.2 ≤ length es * syn_bsize 𝔅)
    (imap (λ j e, ((j * syn_bsize 𝔅)%nat, prfn_bmask e (syn_bsize 𝔅) π)) es).
Proof.
  apply Forall_lookup=> j [o m]. rewrite list_lookup_imap.
  destruct (es !! j) as [e|] eqn:He; [|done]. intros [= <- <-]. simpl.
  rewrite length_prfn_bmask. apply lookup_lt_Some in He. nia.
Qed.

Lemma smask_ext {𝔅} (es: list (prfn 𝔅)) n π :
  smask es n π = list_inserts 0 (smask es (length es * syn_bsize 𝔅) π) (replicate n None).
Proof.
  rewrite /smask. apply fill_fields_prefix; [apply smask_entries_in|].
  intros p ? ?. rewrite lookup_replicate_2 //. rewrite length_replicate in H0. done.
Qed.

Lemma length_smask {𝔅} (es: list (prfn 𝔅)) n π : length (smask es n π) = n.
Proof. by rewrite /smask length_fill_fields length_replicate. Qed.

Local Lemma smask_shift_entries {𝔅} (es1 es2: list (prfn 𝔅)) π :
  imap (λ j e, ((length es1 + j) * syn_bsize 𝔅, prfn_bmask e (syn_bsize 𝔅) π)%nat) es2 =
    (λ e, (length es1 * syn_bsize 𝔅 + e.1, e.2)%nat) <$>
      imap (λ j e, ((j * syn_bsize 𝔅)%nat, prfn_bmask e (syn_bsize 𝔅) π)) es2.
Proof. rewrite fmap_imap. apply imap_ext=> j e _. simpl. f_equal. lia. Qed.

Local Lemma smask_split {𝔅} (es1 es2: list (prfn 𝔅)) n π :
  smask (es1 ++ es2) n π =
    fill_fields (imap (λ j e, ((j * syn_bsize 𝔅)%nat, prfn_bmask e (syn_bsize 𝔅) π)) es1)
      (list_inserts (length es1 * syn_bsize 𝔅) (smask es2 (length es2 * syn_bsize 𝔅) π)
        (replicate n None)).
Proof.
  rewrite /smask imap_app fill_fields_app. f_equal.
  rewrite (smask_shift_entries es1 es2). apply fill_fields_shift; [apply smask_entries_in|].
  intros p ? Hp. rewrite length_replicate in Hp. by rewrite lookup_replicate_2.
Qed.

(** A change of a prefix of a slice. *)
Lemma smask_app_l {𝔅} (es1 es1' es2: list (prfn 𝔅)) n π :
  length es1' = length es1 →
  smask (es1' ++ es2) n π =
    list_inserts 0 (smask es1' (length es1 * syn_bsize 𝔅) π) (smask (es1 ++ es2) n π).
Proof.
  intros Hl. rewrite !smask_split Hl.
  set X := list_inserts _ _ _.
  have HX : ∀ p, p < length es1 * syn_bsize 𝔅 → p < length X → X !! p = Some None.
  { intros p Hp HpX. rewrite /X list_lookup_inserts_out; [|lia].
    rewrite lookup_replicate_2 //. rewrite /X length_inserts length_replicate in HpX. done. }
  rewrite (fill_fields_prefix _ X (length es1 * syn_bsize 𝔅)); [|rewrite -Hl; apply smask_entries_in|done].
  rewrite (fill_fields_prefix _ X (length es1 * syn_bsize 𝔅)); [|apply smask_entries_in|done].
  rewrite list_inserts_twice; [done|by rewrite length_smask length_fill_fields length_replicate].
Qed.


(** A change of a suffix of a slice. *)
Lemma smask_app_r {𝔅} (es1 es2 es2': list (prfn 𝔅)) n π :
  length es2' = length es2 →
  smask (es1 ++ es2') n π =
    list_inserts (length es1 * syn_bsize 𝔅) (smask es2' (length es2 * syn_bsize 𝔅) π)
      (smask (es1 ++ es2) n π).
Proof.
  intros Hl. rewrite !smask_split Hl.
  rewrite !fill_fields_inserts_comm; [|apply smask_entries_in..].
  rewrite list_inserts_twice //. by rewrite !length_smask.
Qed.

Lemma smask_one {𝔅} (e: prfn 𝔅) π : smask [e] (syn_bsize 𝔅) π = prfn_bmask e (syn_bsize 𝔅) π.
Proof.
  rewrite /smask /= /fill_fields /=. apply list_inserts_full.
  by rewrite length_prfn_bmask length_replicate.
Qed.

Lemma plist_to_list_pmap_parray {A} {F: A → Type} {U} (h: ∀ X, F X → U) {X} n
    (xs: plist F (replicate n X)) :
  plist_to_list (pmap (G:=λ _, U) h xs) = h X <$> parray_to_list xs.
Proof.
  induction n as [|n IH]; [by destruct xs|]. destruct xs as [x xs].
  rewrite parray_to_list_cons /=. by rewrite IH.
Qed.

Lemma prfn_bmask_sum {EL 𝔄l} (i: fin (length 𝔄l)) (r: prfn (𝔄l !!ₗ i)) n π :
  prfn_bmask (prfn_sum (EL:=EL) i r) n π =
    list_inserts (enum_offset EL 𝔄l i) (prfn_bmask r (syn_bsize (𝔄l !!ₗ i)) π) (replicate n None).
Proof.
  rewrite /prfn_sum /= psum_at_offset_pinj /bmask_at. f_equal.
  rewrite /enum_offsets /enum_offset. destruct ((enum_ly EL 𝔄l).(el_vars) !! fin_to_nat i) eqn:E.
  - simpl. apply nth_lookup_Some. by rewrite list_lookup_fmap E.
  - rewrite /=. apply nth_overflow. rewrite length_fmap.
    by apply lookup_ge_None_1.
Qed.

(** Merged into an all-[None] mask, a mask is inserted. *)
Lemma bmask_merge_none o mk n :
  bmask_merge o mk (replicate n None) = list_inserts o mk (replicate n None).
Proof.
  apply list_eq=> j. rewrite /bmask_merge list_lookup_imap.
  destruct (decide (j < n)) as [Hj|Hj]; last first.
  { rewrite (lookup_ge_None_2 (replicate n None)); [|rewrite length_replicate; lia].
    rewrite (lookup_ge_None_2 (list_inserts o mk (replicate n None)) j); [done|].
    rewrite length_inserts length_replicate. lia. }
  rewrite lookup_replicate_2 //=.
  destruct (decide (j < o)) as [Hlt|Hge].
  { rewrite decide_False; [|lia]. rewrite list_lookup_inserts_lt; [|lia].
    by rewrite lookup_replicate_2. }
  destruct (decide (o + length mk ≤ j)) as [Hge'|Hlt'].
  { rewrite decide_True; [|lia]. rewrite list_lookup_inserts_ge; [|lia].
    rewrite lookup_replicate_2 // lookup_ge_None_2 //=. lia. }
  rewrite decide_True; [|lia]. rewrite list_lookup_inserts; [|lia|rewrite length_replicate; lia].
  destruct (lookup_lt_is_Some_2 mk (j - o)) as [x ->]; [lia|]. by destruct x.
Qed.


Lemma smask_one_l {𝔅} (e e': prfn 𝔅) n π :
  smask [e'] n π = list_inserts 0 (prfn_bmask e' (syn_bsize 𝔅) π) (smask [e] n π).
Proof.
  have := smask_app_l [e] [e'] [] n π eq_refl. rewrite !app_nil_r /= Nat.add_0_r smask_one. done.
Qed.

(** A change of the element [k] of a slice. *)
Lemma smask_insert {𝔅} (es: list (prfn 𝔅)) k e e' n π :
  es !! k = Some e →
  smask (<[k := e']> es) n π =
    list_inserts (k * syn_bsize 𝔅) (prfn_bmask e' (syn_bsize 𝔅) π) (smask es n π).
Proof.
  intros He. have Hk : k < length es by eapply lookup_lt_Some.
  rewrite insert_take_drop // -{3}(take_drop_middle es k e He).
  set A := take k es. set R := drop (S k) es.
  have HA : length A = k by rewrite /A length_take; lia.
  rewrite (smask_app_r A (e :: R) (e' :: R)) //.
  change (e' :: R) with ([e'] ++ R). rewrite (smask_app_l [e] [e'] R) //. change (length [e]) with 1. rewrite Nat.mul_1_l smask_one.
  rewrite list_inserts_nest; [|rewrite length_smask length_prfn_bmask /=; lia].
  rewrite Nat.add_0_r. change ([e] ++ R) with (e :: R).
  rewrite -(smask_app_r A (e :: R) (e :: R)) // HA //.
Qed.

Lemma smask_insert_self {𝔅} (es: list (prfn 𝔅)) k e n π :
  es !! k = Some e →
  list_inserts (k * syn_bsize 𝔅) (prfn_bmask e (syn_bsize 𝔅) π) (smask es n π) = smask es n π.
Proof. intros He. by rewrite -(smask_insert es k e e) // list_insert_id. Qed.

(** The masks of two element-wise maps that differ only at the element [k]. *)
Lemma smask_imap_at {𝔅 A} (f g: nat → A → prfn 𝔅) (xs: list A) k w n π :
  k < length xs → (∀ j x, j ≠ k → g j x = f j x) →
  smask (imap g xs) n π =
    list_inserts (k * syn_bsize 𝔅) (prfn_bmask (g k (nth k xs w)) (syn_bsize 𝔅) π) (smask (imap f xs) n π).
Proof.
  intros Hk Hfg. rewrite (imap_insert_at f g xs k w) //. eapply smask_insert.
  rewrite list_lookup_imap (nth_lookup_lt xs k w Hk) //.
Qed.

Lemma smask_imap_plug {𝔅 A} (f g: nat → A → prfn 𝔅) (xs: list A) k w h Z n π :
  k < length xs → (∀ j x, j ≠ k → g j x = f j x) → h + length Z ≤ syn_bsize 𝔅 →
  prfn_bmask (g k (nth k xs w)) (syn_bsize 𝔅) π =
    list_inserts h Z (prfn_bmask (f k (nth k xs w)) (syn_bsize 𝔅) π) →
  smask (imap g xs) n π = list_inserts (k * syn_bsize 𝔅 + h) Z (smask (imap f xs) n π).
Proof.
  intros Hk Hfg Hl E. rewrite (smask_imap_at f g xs k w) // E.
  rewrite list_inserts_nest; [|by rewrite length_prfn_bmask].
  rewrite -(smask_imap_at f f xs k w) //.
Qed.

Lemma zip_seq_imap {A B C} (f: nat → A) (g: B → C) (l: list B) :
  zip (f <$> seq 0 (length l)) (g <$> l) = imap (λ j e, (f j, g e)) l.
Proof.
  apply list_eq=> j. rewrite lookup_zip_with list_lookup_imap !list_lookup_fmap.
  destruct (l !! j) eqn:E.
  - rewrite lookup_seq_lt /=; [done|]. by apply lookup_lt_Some in E.
  - rewrite lookup_seq_ge /=; [done|]. by apply lookup_ge_None_1 in E.
Qed.

Lemma prfn_bmask_array {𝔄'} na (ps: plist (λ 𝔅, prfn 𝔅) (replicate na 𝔄')) (es: list (prfn 𝔄')) n π :
  length es = na →
  prfn_bmask (𝔄:=arrayₛ na 𝔄') (inr (parray_set na ps es)) n π = smask es n π.
Proof.
  intros Hl. cbn [prfn_bmask]. rewrite /struct_goffsets struct_offsets_array plist_to_list_pmap_parray.
  rewrite parray_to_list_set //. rewrite /fslot /smask /array_offsets -Hl zip_seq_imap //.
Qed.

(** The mask of a slice of elements of size [sz] is the concatenation of their masks. *)
Lemma smask_concat {𝔅} (es: list (prfn 𝔅)) π :
  smask es (length es * syn_bsize 𝔅) π = concat ((λ e, prfn_bmask e (syn_bsize 𝔅) π) <$> es).
Proof.
  induction es as [|e es IH]; [done|].
  rewrite (smask_split [e] es) /fill_fields /= -/(fill_fields _ _) /= -IH.
  apply list_eq=> p. destruct (decide (p < syn_bsize 𝔅)) as [Hp|Hp].
  - rewrite list_lookup_inserts; [|rewrite length_prfn_bmask; lia|
      rewrite length_inserts length_replicate; lia].
    rewrite lookup_app_l ?length_prfn_bmask // Nat.sub_0_r //.
  - rewrite list_lookup_inserts_ge; [|rewrite length_prfn_bmask; lia].
    rewrite lookup_app_r ?length_prfn_bmask; [|lia].
    destruct (decide (p < syn_bsize 𝔅 + length es * syn_bsize 𝔅)) as [Hp'|Hp'].
    + rewrite list_lookup_inserts; [|rewrite length_smask; lia|rewrite length_replicate; lia].
      by rewrite Nat.add_0_r.
    + rewrite !lookup_ge_None_2 //; rewrite ?length_inserts ?length_smask ?length_replicate; lia.
Qed.

Lemma fit_take_drop (a b: nat) (l: list fbyte) : fit a (take a l) ++ fit b (drop a l) = fit (a + b) l.
Proof.
  rewrite /fit !length_take !length_drop. destruct (decide (a ≤ length l)).
  - rewrite take_take Nat.min_l // Nat.min_l // Nat.sub_diag /= -app_assoc.
    rewrite (_ : a + b - length l = b - (length l - a)); [|lia]. by rewrite /= app_assoc take_take_drop.
  - rewrite take_take Nat.min_r; [|lia]. rewrite (take_ge l a); [|lia]. rewrite drop_ge; [|lia].
    rewrite take_nil /= take_ge; [|lia]. rewrite Nat.min_r; [|lia].
    rewrite -app_assoc -replicate_add. do 2 f_equal. lia.
Qed.

Lemma concat_fit_chunks sz k s (l: list fbyte) :
  concat ((λ j, fit sz (fb_chunk sz j l)) <$> seq s k) = fit (k * sz) (drop (s * sz) l).
Proof.
  induction k as [|k IH] in s |- *; [by rewrite /fit take_0|]. rewrite /= IH /fb_chunk.
  rewrite (_ : S s * sz = s * sz + sz)%nat; [|lia]. by rewrite -drop_drop fit_take_drop.
Qed.

Lemma concat_fmap_some (ls: list (list fbyte)) :
  concat ((λ l: list fbyte, Some <$> l) <$> ls) = Some <$> concat ls.
Proof. induction ls as [|l0 ls IH]; [done|]. by rewrite /= IH fmap_app. Qed.

(** The mask of the element refinements of an array is that of the array. *)
Lemma smask_arr_split {𝔄} k (r: prfn (arrayₛ k 𝔄)) π :
  smask (arr_split r) (k * syn_bsize 𝔄) π = prfn_bmask r (k * syn_bsize 𝔄) π.
Proof.
  transitivity (smask (arr_split r) (length (arr_split r) * syn_bsize 𝔄) π);
    [by rewrite length_arr_split|].
  rewrite smask_concat. destruct r as [[x|x₀ f fb]|rs]; cbn [arr_split].
  - rewrite -list_fmap_compose. cbn [prfn_bmask place_rfn_bmask].
    rewrite (list_fmap_ext _ (λ _, replicate (syn_bsize 𝔄) None)); [|intros; by destruct 𝔄].
    rewrite (_ : ∀ A (l: list A) (n: nat), concat ((λ _, replicate n (@None fbyte)) <$> l) =
      replicate (length l * n) None); [by rewrite length_array_to_list|].
    intros A l n. induction l as [|a l IH]; [done|]. by rewrite /= IH replicate_add.
  - cbn [prfn_bmask place_rfn_bmask].
    have -> : (λ e, prfn_bmask e (syn_bsize 𝔄) π) <$> imap (λ j y, @inl (place_rfn 𝔄) (prfn_struct 𝔄)
        (PlaceProph y (λ π, default (vπ y π) (parray_to_list (f π) !! j))
          (λ π, fb_chunk (syn_bsize 𝔄) j (fb π)))) (array_to_list x₀) =
      (λ j, Some <$> fit (syn_bsize 𝔄) (fb_chunk (syn_bsize 𝔄) j (fb π))) <$> seq 0 k.
    { apply list_eq=> j. rewrite list_lookup_fmap list_lookup_imap list_lookup_fmap.
      destruct (array_to_list x₀ !! j) as [y|] eqn:Hj; simpl.
      - have Hjk : j < k by rewrite -(length_array_to_list x₀); eapply lookup_lt_Some.
        rewrite lookup_seq_lt //=. f_equal. by destruct 𝔄.
      - apply lookup_ge_None in Hj. rewrite length_array_to_list in Hj. by rewrite lookup_seq_ge. }
    rewrite (_ : (λ j, Some <$> fit (syn_bsize 𝔄) (fb_chunk (syn_bsize 𝔄) j (fb π))) <$> seq 0 k =
      (λ l: list fbyte, Some <$> l) <$> ((λ j, fit (syn_bsize 𝔄) (fb_chunk (syn_bsize 𝔄) j (fb π))) <$> seq 0 k));
      [|by rewrite -list_fmap_compose].
    by rewrite concat_fmap_some concat_fit_chunks drop_0.
  - rewrite -smask_concat length_parray_to_list.
    rewrite -{2}(parray_set_to_list k rs) prfn_bmask_array //. apply length_parray_to_list.
Qed.

(** A fold over the entries of a union in which only the entry [i] acts. *)
Lemma popt_fold_offset_id {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A} offsets
    (xl: plist (λ X, option (F X)) Xl) b :
  (∀ (j: fin (length Xl)) a acc, xl -!! j = Some a → f _ (nth (fin_to_nat j) offsets 0%nat) a acc = acc) →
  popt_fold_offset f offsets xl b = b.
Proof.
  induction Xl as [|X Xl IH] in offsets, xl |- *; [done|]. destruct xl as [o xl]. intros H.
  cbn [popt_fold_offset]. rewrite IH.
  - destruct o as [a|]; [|done]. have := H 0%fin a b eq_refl. by destruct offsets.
  - intros j a acc Ha. have := H (FS j) a acc Ha. simpl. by destruct offsets; [destruct (fin_to_nat j)|].
Qed.

Lemma popt_fold_offset_only {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A} offsets
    (xl: plist (λ X, option (F X)) Xl) (i: fin (length Xl)) b :
  (∀ (j: fin (length Xl)) a acc, j ≠ i → xl -!! j = Some a →
     f _ (nth (fin_to_nat j) offsets 0%nat) a acc = acc) →
  popt_fold_offset f offsets xl b = popt_fold_offset f offsets (ponly i (xl -!! i)) b.
Proof.
  induction Xl as [|X Xl IH] in offsets, xl, i |- *; [inv_fin i|]. destruct xl as [o xl].
  inv_fin i.
  - intros H. simpl. rewrite popt_fold_offset_pnone popt_fold_offset_id //.
    intros j a acc Ha. have := H (FS j) a acc ltac:(done) Ha. simpl.
    by destruct offsets; [destruct (fin_to_nat j)|].
  - intros i H. simpl. rewrite (IH _ _ i).
    + destruct o as [a|]; [|done]. have := H 0%fin a _ ltac:(done) eq_refl. by destruct offsets.
    + intros j a acc Hne Ha. have := H (FS j) a acc (λ E, Hne (Fin.FS_inj _ _ E)) Ha.
      simpl. by destruct offsets; [destruct (fin_to_nat j)|].
Qed.

Lemma bmask_merge_nones o m acc : bmask_merge o (replicate m None) acc = acc.
Proof.
  apply list_eq=> k. rewrite /bmask_merge list_lookup_imap.
  destruct (acc !! k) as [a|]; [|done]. simpl. case_decide; [|done].
  destruct (replicate m None !! (k - o)) eqn:E; [|done]. by apply lookup_replicate in E as [-> _].
Qed.

(** A fold over the entries of two unions whose entries act in the same way. *)
Lemma popt_fold_offset_ext_l {A B} {F: A → Type} (f: ∀ X, nat → F X → B → B) {Xl: list A} offsets
    (xl xl': plist (λ X, option (F X)) Xl) b :
  (∀ j, match xl -!! j, xl' -!! j with
        | Some a, Some a' => ∀ o b', f _ o a b' = f _ o a' b'
        | None, None => True
        | _, _ => False
        end) →
  popt_fold_offset f offsets xl b = popt_fold_offset f offsets xl' b.
Proof.
  induction Xl as [|X Xl IH] in offsets, xl, xl' |- *; intros H; [done|].
  destruct xl as [o xl], xl' as [o' xl']. cbn [popt_fold_offset].
  rewrite (IH _ xl xl' (λ j, H (FS j))).
  have := H 0%fin. simpl. destruct o, o'; [intros Ha; by rewrite Ha|done..].
Qed.

(** A merged mask that is [None] on the range of an inserted mask commutes with the insertion. *)
Lemma bmask_merge_inserts_comm o o' (mk mk' acc: list (option fbyte)) :
  (∀ k, o' ≤ o + k < o' + length mk' → mjoin (mk !! k) = None) →
  bmask_merge o mk (list_inserts o' mk' acc) = list_inserts o' mk' (bmask_merge o mk acc).
Proof.
  intros H. apply list_eq=> j.
  destruct (decide (j < length acc)) as [Hj|Hj]; last first.
  { rewrite !lookup_ge_None_2 //; rewrite /bmask_merge ?length_inserts ?length_imap ?length_inserts; lia. }
  destruct (decide (o' ≤ j < o' + length mk')) as [Hin|Hout].
  - rewrite /bmask_merge list_lookup_imap list_lookup_inserts //.
    rewrite list_lookup_inserts; [|done|by rewrite length_imap].
    destruct (mk' !! (j - o')) as [a|]; [|done]. simpl. case_decide; [|done].
    rewrite H; [done|lia].
  - rewrite /bmask_merge list_lookup_imap list_lookup_inserts_out //.
    rewrite list_lookup_inserts_out // list_lookup_imap //.
Qed.

(** Merged at a range where the accumulator is [None], a mask replaces another one of the same
    length. *)
Lemma bmask_merge_replace o (mk1 mk2 acc: list (option fbyte)) :
  length mk1 = length mk2 →
  (∀ k, o ≤ k < o + length mk2 → mjoin (acc !! k) = None) →
  bmask_merge o mk2 acc = list_inserts o mk2 (bmask_merge o mk1 acc).
Proof.
  intros Hl H. apply list_eq=> j.
  destruct (decide (j < length acc)) as [Hj|Hj]; last first.
  { rewrite !lookup_ge_None_2 //; rewrite /bmask_merge ?length_inserts ?length_imap; lia. }
  destruct (decide (o ≤ j < o + length mk2)) as [Hin|Hout].
  - rewrite list_lookup_inserts; [|done|by rewrite /bmask_merge length_imap].
    rewrite /bmask_merge list_lookup_imap.
    destruct (lookup_lt_is_Some_2 acc j Hj) as [a Ha]. have Ha' := H j Hin.
    rewrite Ha /= in Ha'. rewrite Ha Ha' /=.
    rewrite decide_True; [|lia]. destruct (lookup_lt_is_Some_2 mk2 (j - o)) as [c ->]; [lia|].
    by destruct c.
  - rewrite list_lookup_inserts_out // /bmask_merge !list_lookup_imap.
    destruct (acc !! j) as [a|]; [|done]. simpl. case_decide; [|done].
    rewrite !lookup_ge_None_2 //; lia.
Qed.

Lemma bmask_merge_none_in o o' n (mk acc: list (option fbyte)) :
  (∀ k, o' ≤ o + k < o' + n → mjoin (mk !! k) = None) →
  (∀ k, o' ≤ k < o' + n → mjoin (acc !! k) = None) →
  ∀ k, o' ≤ k < o' + n → mjoin (bmask_merge o mk acc !! k) = None.
Proof.
  intros Hm Ha k Hk. rewrite /bmask_merge list_lookup_imap.
  have := Ha k Hk. destruct (acc !! k) as [a|]; [|done]. simpl. intros ->.
  case_decide; [|done]. rewrite (Hm (k - o)); [done|lia].
Qed.

(** The masks merged over the entries [xl] are [None] on a range where every entry and the
    accumulator are. *)
Lemma popt_fold_offset_bmask_none {A} {F: A → Type} (mf: ∀ X, F X → list (option fbyte)) {Xl: list A}
    offsets (xl: plist (λ X, option (F X)) Xl) acc o' n :
  (∀ (j: fin (length Xl)) a, xl -!! j = Some a → ∀ k,
     o' ≤ nth (fin_to_nat j) offsets 0%nat + k < o' + n → mjoin (mf _ a !! k) = None) →
  (∀ k, o' ≤ k < o' + n → mjoin (acc !! k) = None) →
  ∀ k, o' ≤ k < o' + n →
    mjoin (popt_fold_offset (λ X o a acc, bmask_merge o (mf X a) acc) offsets xl acc !! k) = None.
Proof.
  induction Xl as [|X Xl IH] in offsets, xl |- *; [done|]. destruct xl as [ox xl]. intros Hx Ha.
  have IH' : ∀ k, o' ≤ k < o' + n →
      mjoin (popt_fold_offset (λ X o a acc, bmask_merge o (mf X a) acc) (tail offsets) xl acc !! k) = None.
  { apply IH; [|done]. intros j a Hj k Hk. apply (Hx (FS j) a Hj k).
    destruct offsets; [destruct (fin_to_nat j)|]; simpl in *; lia. }
  cbn [popt_fold_offset]. destruct ox as [a|]; [|done].
  apply bmask_merge_none_in; [|done]. intros k Hk. apply (Hx 0%fin a eq_refl k).
  destruct offsets; simpl in *; lia.
Qed.

(** The masks merged over the entries [xl], with the entry [i] replaced, if the masks of the
    other entries are [None] on its range. *)
Lemma popt_fold_offset_bmask_replace {A} {F: A → Type} (mf: ∀ X, F X → list (option fbyte)) {Xl: list A}
    offsets (xl: plist (λ X, option (F X)) Xl) (i: fin (length Xl)) (a1 a2: F (Xl !!ₗ i)) s acc :
  length (mf _ a1) = s → length (mf _ a2) = s →
  (∀ (j: fin (length Xl)) a, j ≠ i → xl -!! j = Some a → ∀ k,
     nth (fin_to_nat i) offsets 0%nat ≤ nth (fin_to_nat j) offsets 0%nat + k < nth (fin_to_nat i) offsets 0%nat + s →
     mjoin (mf _ a !! k) = None) →
  (∀ k, nth (fin_to_nat i) offsets 0%nat ≤ k < nth (fin_to_nat i) offsets 0%nat + s → mjoin (acc !! k) = None) →
  popt_fold_offset (λ X o a acc, bmask_merge o (mf X a) acc) offsets (pset xl i (Some a2)) acc =
    list_inserts (nth (fin_to_nat i) offsets 0%nat) (mf _ a2)
      (popt_fold_offset (λ X o a acc, bmask_merge o (mf X a) acc) offsets (pset xl i (Some a1)) acc).
Proof.
  induction Xl as [|X Xl IH] in offsets, xl, i, a1, a2 |- *; [inv_fin i|]. destruct xl as [ox xl].
  revert a1 a2. inv_fin i.
  - intros a1 a2 H1 H2 Hs Hacc.
    have Hrest : ∀ k, nth 0 offsets 0%nat ≤ k < nth 0 offsets 0%nat + s →
        mjoin (popt_fold_offset (λ X o a acc, bmask_merge o (mf X a) acc) (tail offsets) xl acc !! k) = None.
    { apply popt_fold_offset_bmask_none; [|done]. intros j a Hj k Hk.
      apply (Hs (FS j) a ltac:(intros E; inversion E) Hj k). destruct offsets; [destruct (fin_to_nat j)|]; simpl in *; lia. }
    simpl. destruct offsets as [|o0 offsets]; simpl in *;
      (apply bmask_merge_replace; [exact (eq_trans H1 (eq_sym H2))|]); rewrite H2; apply Hrest.
  - intros i a1 a2 H1 H2 Hs Hacc.
    have Hnth : nth (fin_to_nat (FS i)) offsets 0%nat = nth (fin_to_nat i) (tail offsets) 0%nat.
    { destruct offsets; [destruct (fin_to_nat i)|]; done. }
    have IH' := IH (tail offsets) xl i a1 a2 H1 H2.
    simpl. rewrite IH'; last first.
    { rewrite -Hnth. intros k Hk. by apply Hacc. }
    { rewrite -Hnth. intros j a Hne Hj k Hk. apply (Hs (FS j) a (λ E, Hne (Fin.FS_inj _ _ E)) Hj k).
      destruct offsets; [destruct (fin_to_nat j)|]; simpl in *; lia. }
    rewrite -Hnth. destruct ox as [a|]; [|done].
    apply bmask_merge_inserts_comm. intros k Hk. apply (Hs 0%fin a ltac:(intros E; inversion E) eq_refl k).
    destruct offsets; simpl in *; lia.
Qed.

(** The mask of an unfolded union with the field [i] replaced, if the masks of the other
    valid fields are [None] on its range. *)
Lemma prfn_bmask_union_replace {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l)
    (i: fin (length 𝔄l)) (r1 r2: prfn (𝔄l !!ₗ i)) n π :
  (∀ (j: fin (length 𝔄l)) rj, j ≠ i → rs -!! j = Some rj → ∀ k,
     (union_offset UL 𝔄l i ≤ union_offset UL 𝔄l j + k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat →
     mjoin (prfn_bmask rj (syn_bsize (𝔄l !!ₗ j)) π !! k) = None) →
  prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, pset rs i (Some r2))) n π =
    list_inserts (union_offset UL 𝔄l i) (prfn_bmask r2 (syn_bsize (𝔄l !!ₗ i)) π)
      (prfn_bmask (𝔄:=unionₛ UL 𝔄l) (inr (rc, pset rs i (Some r1))) n π).
Proof.
  intros Hs. cbn [prfn_bmask snd].
  apply (popt_fold_offset_bmask_replace (λ X r', prfn_bmask (𝔄:=X) r' (syn_bsize X) π)
    (union_offsets UL 𝔄l) rs i r1 r2 (syn_bsize (𝔄l !!ₗ i)) (replicate n None)).
  - apply length_prfn_bmask.
  - apply length_prfn_bmask.
  - exact Hs.
  - intros k _. destruct (decide (k < n)).
    + by rewrite lookup_replicate_2.
    + rewrite lookup_ge_None_2 // length_replicate. lia.
Qed.

Section bmask_plug.
  Context `{!typeG Σ}.

  (** The size of the slot of the hole of [K] (of metadata [pm]) in the mask of a region of
      [n] bytes ([prfn_bmask]). *)
  Fixpoint pctx_hslot {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → ptr_meta → nat → nat :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → ptr_meta → nat → nat with
    | PHole => λ _ _ n, n
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u _ K _ => λ x pm _,
        pctx_hslot K (phd (psepr x)) pm
          (if u then mty_size (lm_vmty (syn_meta 𝔄) (pctx_rpmeta K (phd (psepr x)) pm))
           else syn_bsize 𝔄)
    | @PSum _ _ _ 𝔄l _ _ i w K => λ x pm _,
        pctx_hslot K (psum_proj_or i x w) pm (syn_bsize (𝔄l !!ₗ i))
    | @PUnionF _ _ _ 𝔄l _ _ _ i w K => λ x pm _,
        pctx_hslot K (union_get i x w) pm (syn_bsize (𝔄l !!ₗ i))
    | POpened _ _ _ K => pctx_hslot K
    | @PConcatL _ _ _ 𝔄' K _ px => λ xs pm _,
        pctx_hslot K (take (px_len px (length xs)) xs) pm (length (take (px_len px (length xs)) xs) * syn_bsize 𝔄')
    | @PConcatR _ _ _ 𝔄' _ K px => λ xs pm _,
        pctx_hslot K (drop (px_len px (length xs)) xs) pm (length (drop (px_len px (length xs)) xs) * syn_bsize 𝔄')
    | @PElem _ _ _ 𝔄' w K => λ xs pm _, pctx_hslot K (hd w xs) pm (syn_bsize 𝔄')
    | @PAsSlice _ _ _ 𝔄' n _ _ K => λ xs pm _,
        pctx_hslot K (array_to_list xs) pm (n * syn_bsize 𝔄')
    | @PAsArray _ _ _ 𝔄' k _ _ w K => λ xs pm _,
        pctx_hslot K (parray_set k w xs) pm (k * syn_bsize 𝔄')
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ xs pm _,
        pctx_hslot K (nth (px_len px 0) xs w) pm (syn_bsize 𝔄')
    | _ => λ _ _ n, n
    end.

  (** The slot of the hole fits in the slot of each node of [K] on the path, and the slots of
      the fields before it in a struct are disjoint from it. *)
  Fixpoint pctx_hfits {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → lpath → ptr_meta → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → ptr_meta → Prop with
    | PHole => λ _ _ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u lb K la => λ x ζm q pm,
        (pctx_hole_offset K (phd (psepr x)) +
          pctx_hslot K (phd (psepr x)) pm
            (if u then mty_size (lm_vmty (syn_meta 𝔄) (pctx_rpmeta K (phd (psepr x)) pm))
             else syn_bsize 𝔄) ≤
         (if u then mty_size (lm_vmty (syn_meta 𝔄) (pctx_rpmeta K (phd (psepr x)) pm))
          else syn_bsize 𝔄))%nat ∧
        (∀ j o' s', j < length 𝔄lb →
          zip (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x))
            (plist_to_list (pmap (G:=λ _, nat) (λ X r, fslot u r) (fields_rfn ζm q lb 0 (psepl x))))
            !! j = Some (o', s') →
          o' + s' ≤ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) ∨
          struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) +
            (if u then mty_size (lm_vmty (syn_meta 𝔄) (pctx_rpmeta K (phd (psepr x)) pm))
             else syn_bsize 𝔄) ≤ o')%nat ∧
        pctx_hfits K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) pm
    | @PSum _ _ _ 𝔄l _ _ i w K => λ x ζm q pm,
        (pctx_hole_offset K (psum_proj_or i x w) +
          pctx_hslot K (psum_proj_or i x w) pm (syn_bsize (𝔄l !!ₗ i)) ≤ syn_bsize (𝔄l !!ₗ i))%nat ∧
        pctx_hfits K (psum_proj_or i x w) ζm (false :: q) pm
    | @PUnionF _ _ _ 𝔄l _ _ _ i w K => λ x ζm q pm,
        (pctx_hole_offset K (union_get i x w) +
          pctx_hslot K (union_get i x w) pm (syn_bsize (𝔄l !!ₗ i)) ≤ syn_bsize (𝔄l !!ₗ i))%nat ∧
        pctx_hfits K (union_get i x w) ζm (fcode i ++ q) pm
    | POpened _ _ _ K => pctx_hfits K
    | @PConcatL _ _ _ 𝔄' K _ px => λ xs ζm q pm,
        (pctx_hole_offset K (take (px_len px (length xs)) xs) +
          pctx_hslot K (take (px_len px (length xs)) xs) pm (length (take (px_len px (length xs)) xs) * syn_bsize 𝔄') ≤
         length (take (px_len px (length xs)) xs) * syn_bsize 𝔄')%nat ∧
        pctx_hfits K (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q) pm
    | @PConcatR _ _ _ 𝔄' _ K px => λ xs ζm q pm,
        (pctx_hole_offset K (drop (px_len px (length xs)) xs) +
          pctx_hslot K (drop (px_len px (length xs)) xs) pm (length (drop (px_len px (length xs)) xs) * syn_bsize 𝔄') ≤
         length (drop (px_len px (length xs)) xs) * syn_bsize 𝔄')%nat ∧
        pctx_hfits K (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q) pm
    | @PElem _ _ _ 𝔄' w K => λ xs ζm q pm,
        (pctx_hole_offset K (hd w xs) + pctx_hslot K (hd w xs) pm (syn_bsize 𝔄') ≤ syn_bsize 𝔄')%nat ∧
        pctx_hfits K (hd w xs) ζm (fcode 0 ++ q) pm
    | @PAsSlice _ _ _ 𝔄' n _ _ K => λ xs ζm q pm,
        (pctx_hole_offset K (array_to_list xs) + pctx_hslot K (array_to_list xs) pm (n * syn_bsize 𝔄') ≤
         n * syn_bsize 𝔄')%nat ∧
        pctx_hfits K (array_to_list xs) ζm (fcode 0 ++ q) pm
    | @PAsArray _ _ _ 𝔄' k _ _ w K => λ xs ζm q pm,
        (pctx_hole_offset K (parray_set k w xs) + pctx_hslot K (parray_set k w xs) pm (k * syn_bsize 𝔄') ≤
         k * syn_bsize 𝔄')%nat ∧
        pctx_hfits K (parray_set k w xs) ζm (fcode 0 ++ q) pm
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ xs ζm q pm,
        (pctx_hole_offset K (nth (px_len px 0) xs w) +
          pctx_hslot K (nth (px_len px 0) xs w) pm (syn_bsize 𝔄') ≤ syn_bsize 𝔄')%nat ∧
        pctx_hfits K (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q) pm
    | _ => λ _ _ _ _, True
    end.

  (** At each field step of an unfolded union on the path of [K], the masks of the valid
      siblings are [None] on the range of the field of the hole. *)
  Fixpoint pctx_umsep {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → blk_map → lpath → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → blk_map → lpath → Prop with
    | PHole => λ _ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la L u lb K la => λ x ζm q,
        pctx_umsep K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q)
    | @PSum _ _ _ 𝔄l _ _ i w K => λ x ζm q, pctx_umsep K (psum_proj_or i x w) ζm (false :: q)
    | @PUnionF _ _ _ 𝔄l UL _ os i w K => λ x ζm q,
        (∀ (j: fin (length 𝔄l)) rj, j ≠ i → uentries_rfn os ζm q x.2 -!! j = Some rj → ∀ π k,
          (union_offset UL 𝔄l i ≤ union_offset UL 𝔄l j + k < union_offset UL 𝔄l i + syn_bsize (𝔄l !!ₗ i))%nat →
          mjoin (prfn_bmask rj (syn_bsize (𝔄l !!ₗ j)) π !! k) = None) ∧
        pctx_umsep K (union_get i x w) ζm (fcode i ++ q)
    | POpened _ _ _ K => pctx_umsep K
    | @PConcatL _ _ _ 𝔄' K _ px => λ xs ζm q, pctx_umsep K (take (px_len px (length xs)) xs) ζm (fcode 0 ++ q)
    | @PConcatR _ _ _ 𝔄' _ K px => λ xs ζm q, pctx_umsep K (drop (px_len px (length xs)) xs) ζm (fcode 1 ++ q)
    | @PElem _ _ _ 𝔄' w K => λ xs ζm q, pctx_umsep K (hd w xs) ζm (fcode 0 ++ q)
    | @PAsSlice _ _ _ 𝔄' n _ _ K => λ xs ζm q, pctx_umsep K (array_to_list xs) ζm (fcode 0 ++ q)
    | @PAsArray _ _ _ 𝔄' k _ _ w K => λ xs ζm q, pctx_umsep K (parray_set k w xs) ζm (fcode 0 ++ q)
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ xs ζm q,
        pctx_umsep K (nth (px_len px 0) xs w) ζm (fcode (px_len px 0) ++ q)
    | _ => λ _ _ _, True
    end.

  Lemma fslot_rpmeta {𝔅 𝔄} u (K: pctx 𝔅 𝔄) x ζm q r :
    pctx_swf K → pctx_tpmok K →
    fslot u (pctx_rfn K x ζm q r) =
      if u then mty_size (lm_vmty (syn_meta 𝔄) (pctx_rpmeta K x (prfn_pmeta r))) else syn_bsize 𝔄.
  Proof.
    intros. rewrite /fslot. destruct u; [|done].
    rewrite -(pctx_rfn_rpmeta K x ζm q r) //.
  Qed.

  Lemma length_pmap_bmask {𝔄l} u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) π :
    length <$> plist_to_list (pmap (G:=λ _, list (option fbyte))
      (λ X r', prfn_bmask (𝔄:=X) r' (fslot u r') π) rs) =
    plist_to_list (pmap (G:=λ _, nat) (λ X r, fslot u r) rs).
  Proof.
    induction 𝔄l as [|X 𝔄l IH]; [done|]. destruct rs as [r rs]. simpl.
    rewrite length_prfn_bmask. f_equal. apply IH.
  Qed.

  (** The plug law of the masks: the mask of a region with the refinement [r'] at the hole of
      [K] is the mask with [r] at the hole, with the mask of [r'] at the slot of the hole. *)
  Lemma prfn_bmask_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q (r r': prfn 𝔅) n π :
    pctx_in_region K → pctx_in K x → pctx_swf K → pctx_tpmok K → pctx_hfits K x ζm q (prfn_pmeta r) →
    prfn_pmeta r' = prfn_pmeta r → prfn_pmeta r = syn_pmeta (pctx_get K x) → pctx_umsep K x ζm q →
    prfn_bmask (pctx_rfn K x ζm q r') n π =
      list_inserts (pctx_hole_offset K x) (prfn_bmask r' (pctx_hslot K x (prfn_pmeta r) n) π)
        (prfn_bmask (pctx_rfn K x ζm q r) n π).
  Proof.
    intros Hreg Hin Hsw Htp Hf Hpm Hpmx Hms.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in r, r', Hpm, Hpmx, x, ζm, q, n, Hreg, Hin, Hsw, Htp, Hf, Hms |- *;
      with_strategy opaque [syn_pmeta] simpl in Hreg, Hin, Hsw, Htp, Hf, Hms; try done.
    - simpl. rewrite list_inserts_full //. by rewrite !length_prfn_bmask.
    - (* a field *)
      destruct Hf as (Hfit & Hd & Hf). destruct Htp as [Htl Htp].
      have E : ∀ r0, prfn_pmeta r0 = prfn_pmeta r →
          prfn_pmeta (pctx_rfn (GPField L u lb K la) x ζm q r0) = syn_pmeta x.
      { intros r0 H0. apply pctx_rfn_pmeta_get; [done|by split|by rewrite H0]. }
      cbn [pctx_rfn pctx_hole_offset pctx_hslot prfn_bmask].
      rewrite (E r') // (E r) //.
      rewrite !pmap_app /= !plist_to_list_app_cons.
      rewrite (fslot_rpmeta u K _ ζm _ r') // (fslot_rpmeta u K _ ζm _ r) // Hpm.
      set s := (if u then mty_size _ else _).
      set ma := plist_to_list (pmap _ (fields_rfn ζm q lb 0 (psepl x))).
      have Hma : length ma = length 𝔄lb by rewrite /ma length_plist_to_list.
      have Ho : struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! length ma =
          Some (struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)).
      { rewrite Hma. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      have Hdm : ∀ j o' m'', j < length ma → zip (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x)) ma !! j = Some (o', m'') →
          o' + length m'' ≤ struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb) ∨
          struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb) +
            length (prfn_bmask (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r) s π) ≤ o'.
      { intros j o' m'' Hj Hz. rewrite length_prfn_bmask. apply (Hd j); [lia|].
        rewrite lookup_zip_with in Hz. rewrite lookup_zip_with -(length_pmap_bmask u _ π).
        destruct (struct_goffsets L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) !! j); [|done]. simpl in Hz |- *.
        rewrite list_lookup_fmap -/ma. destruct (ma !! j); [|done]. simpl in Hz |- *.
        by injection Hz as -> ->. }
      rewrite (fill_fields_replace_mid _ ma _
        (prfn_bmask (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r) s π) _ _ _ Ho);
        [|by rewrite !length_prfn_bmask|done].
      rewrite (IH _ _ _ r r') //.
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask].
      rewrite fill_fields_self_mid //.
    - (* a sum *)
      destruct Hf as [Hfit Hf]. rewrite /psum_proj_or in Hfit Hf Hms |- *. cbn [pctx_rfn pctx_hole_offset pctx_hslot].
      destruct (psum_proj i x) as [y|] eqn:Hy; [|done]. rewrite /psum_proj_or Hy.
      have Hpy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /psum_proj_or Hy in Hpmx.
      rewrite !prfn_bmask_sum (IH y _ _ r r') //.
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask].
      done.
    - (* left part of a slice *)
      destruct Hin as (_ & Hk & Hs & Hsh & Hin). destruct Hsw as (_ & _ & Hsw).
      destruct Hf as [Hfit Hf]. cbn [pctx_rfn pctx_hole_offset pctx_hslot].
      have IH' := IH _ _ _ r r' (length (take (px_len px (length x)) x) * syn_bsize 𝔄s) Hreg Hin Hsw Htp Hf Hpm Hpmx Hms.
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      revert IH' E1 L1 E1' L1' Hfit.
      destruct (pctx_rfn K (take (px_len px (length x)) x) _ _ r) as [?|es1]; [done|].
      destruct (pctx_rfn K (take (px_len px (length x)) x) _ _ r') as [?|es1']; [done|].
      intros IH' _ L1 _ L1' Hfit. cbn [prfn_list] in *. rewrite !prfn_bmask_slice in IH' |- *.
      rewrite (smask_app_l es1 es1'); [|lia]. rewrite L1 IH'.
      rewrite list_inserts_nest; [|by rewrite length_smask length_prfn_bmask].
      rewrite /= -L1 -(smask_app_l es1 es1) //.
    - (* right part of a slice *)
      destruct Hin as (_ & Hk & Hsh & Hs & Hin). destruct Hsw as (_ & _ & Hsw).
      destruct Hf as [Hfit Hf]. cbn [pctx_rfn pctx_hole_offset pctx_hslot].
      have IH' := IH _ _ _ r r' (length (drop (px_len px (length x)) x) * syn_bsize 𝔄s) Hreg Hin Hsw Htp Hf Hpm Hpmx Hms.
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r' Hs Hsw) as [E1' L1'].
      have L0 := length_lty_rfn_pshape l0 (take (px_len px (length x)) x) ζm (fcode 0 ++ q) Hsh.
      revert IH' E1 L1 E1' L1' Hfit.
      destruct (pctx_rfn K (drop (px_len px (length x)) x) _ _ r) as [?|es2]; [done|].
      destruct (pctx_rfn K (drop (px_len px (length x)) x) _ _ r') as [?|es2']; [done|].
      intros IH' _ L1 _ L1' Hfit. cbn [prfn_list] in *. rewrite !prfn_bmask_slice in IH' |- *.
      rewrite (smask_app_r _ es2 es2'); [|by rewrite L1 L1']. rewrite L1 IH'.
      rewrite list_inserts_nest; [|by rewrite length_smask length_prfn_bmask].
      rewrite -L1 -(smask_app_r _ es2 es2) // L0 length_take_le //.
    - (* the element of a slice of one element *)
      destruct Hin as [Hl Hin]. destruct Hf as [Hfit Hf].
      destruct x as [|x0 [|??]]; [done| |done]. cbn [pctx_rfn pctx_hole_offset pctx_hslot hd] in Hin, Hfit, Hf |- *.
      rewrite !fmap_nil !prfn_bmask_slice (smask_one_l (pctx_rfn K x0 ζm (fcode 0 ++ q) r)).
      rewrite (IH _ _ _ r r') //.
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask].
      rewrite /= -smask_one_l //.
    - (* the slice place of an array *)
      destruct Hin as [Hs Hin]. destruct Hsw as [_ Hsw]. destruct Hf as [Hfit Hf].
      cbn [pctx_rfn pctx_hole_offset pctx_hslot].
      have IH' := IH _ _ _ r r' (na * syn_bsize 𝔄s) Hreg Hin Hsw Htp Hf Hpm Hpmx Hms.
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r' Hs Hsw) as [E1' L1'].
      rewrite length_array_to_list in L1 L1'.
      revert IH' E1 L1 E1' L1' Hfit.
      destruct (pctx_rfn K (array_to_list x) _ _ r) as [?|es]; [done|].
      destruct (pctx_rfn K (array_to_list x) _ _ r') as [?|es']; [done|].
      intros IH' _ L1 _ L1' Hfit. cbn [prfn_list] in *. rewrite !prfn_bmask_slice in IH'.
      rewrite (prfn_bmask_array na _ es') // (prfn_bmask_array na _ es) //.
      rewrite (smask_ext es') L1' IH'.
      rewrite list_inserts_nest; [|by rewrite length_smask length_prfn_bmask].
      have -> : smask es n π = list_inserts 0 (smask es (na * syn_bsize 𝔄s) π) (replicate n None)
        by rewrite -L1 -smask_ext.
      done.
    - (* a union field *)
      destruct Hin as (Hp & Hin). destruct Hf as [Hfit Hf]. destruct Htp as [_ Htp].
      cbn [pctx_rfn pctx_hole_offset pctx_hslot]. rewrite !decide_True //.
      destruct Hms as [Hsib Hms].
      destruct (x.2 -!! i) as [y|] eqn:Hy; try rewrite Hy in Hin; [|done].
      have Hpy : prfn_pmeta r = syn_pmeta (pctx_get K y) by rewrite /= /union_get Hy in Hpmx.
      rewrite (union_get_Some i x y w Hy) in Hfit Hf Hms |- *.
      rewrite (prfn_bmask_union_replace _ _ i (pctx_rfn K y ζm (fcode i ++ q) r)
        (pctx_rfn K y ζm (fcode i ++ q) r')); [|intros j rj Hj Hrj k; by apply Hsib].
      rewrite (IH y _ _ r r') //.
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask].
      f_equal. symmetry. apply prfn_bmask_union_replace. intros j rj Hj Hrj k. by apply Hsib.
    - by apply IH.
    - (* a part seen as an array *)
      destruct Hin as [Hl Hin]. destruct Hf as [Hfit Hf]. cbn [pctx_rfn pctx_hole_offset pctx_hslot].
      rewrite !arr_rfn_len // !prfn_bmask_slice (smask_ext (arr_split (pctx_rfn K _ _ _ r')))
        (smask_ext (arr_split (pctx_rfn K _ _ _ r))) !length_arr_split !smask_arr_split.
      rewrite (IH _ _ _ r r') //.
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask]. done.
    - (* the focused element of a slice *)
      destruct Hin as (_ & Hk & Hin). destruct Hf as [Hfit Hf].
      cbn [pctx_rfn pctx_hole_offset pctx_hslot] in Hfit |- *. rewrite !prfn_bmask_slice.
      apply (smask_imap_plug _ _ x (px_len px 0) w); [done|intros j ? Hj; by rewrite !decide_False|..].
      + rewrite length_prfn_bmask. lia.
      + rewrite !decide_True //. by apply IH.
  Qed.

  (** The rest of a place gives the separation of the masks at the union steps of its path. *)
  Lemma pctx_obgownb_umsep {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk o v iv n pm m x ζm q r tπh Xh bkh tπ d g tid l :
    pctx_obgownb bk o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢ ⌜pctx_umsep K x ζm q⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH]
      in r, bk, v, iv, m, x, ζm, q, tπ, d, l |- *; cbn [pctx_obgownb pctx_umsep]; iIntros "H".
    - done.
    - iDestruct "H" as (tπsb tπk tπsa bs) "(_ & _ & _ & H & _)". by iApply IH.
    - done.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|]; [|done].
      iDestruct "H" as (b1 b2 tπ') "(_ & _ & H)". by iApply IH.
    - done.
    - done.
    - done.
    - iDestruct "H" as "(_ & %tπ1 & %tπ2 & _ & H & _)". by iApply IH.
    - iDestruct "H" as "(_ & %tπ1 & %tπ2 & _ & _ & _ & H)". by iApply IH.
    - iDestruct "H" as "(_ & %tπ1 & _ & H)". by iApply IH.
    - iDestruct "H" as "(_ & H & _)". by iApply IH.
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|done].
      iDestruct "H" as "(_ & _ & %γ & %fbs & %tπs & %Hpure & _ & _ & _ & _ & H)".
      destruct Hpure as (_ & _ & _ & _ & _ & _ & Hms & _).
      rewrite (union_get_Some i x y w Hy). iDestruct (IH with "H") as %?. iPureIntro. split; [|done].
      intros j rj Hj Hrj π k Hk. apply (Hms i j rj); [by intros E; apply Hj| | |done].
      + rewrite (pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). by eexists.
      + by rewrite (pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))).
    - iDestruct "H" as "[_ H]". by iApply IH.
    - iDestruct "H" as "(_ & H)". by iApply IH.
    - iDestruct "H" as "(_ & %tπs & %tπk & _ & _ & _ & _ & H)". by iApply IH.
  Qed.
End bmask_plug.

Section bmask_bset.
  Context `{!typeG Σ}.

  Lemma take_concat_bset {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (xs: list (~~𝔄)) k o fb :
    take k (pctx_bset K (take k xs) o fb ++ drop k xs) = pctx_bset K (take k xs) o fb.
  Proof.
    rewrite take_app take_ge; [|rewrite pctx_bset_length length_take; lia].
    rewrite (_ : take (_ - _) (drop _ _) = []) ?app_nil_r //.
    rewrite pctx_bset_length length_take. destruct (decide (k ≤ length xs)).
    + by rewrite Nat.min_l // Nat.sub_diag.
    + rewrite (drop_ge xs); [apply take_nil|lia].
  Qed.
  Lemma drop_concat_bset {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (xs: list (~~𝔄)) k o fb :
    drop k (take k xs ++ pctx_bset K (drop k xs) o fb) = pctx_bset K (drop k xs) o fb.
  Proof.
    rewrite drop_app drop_ge ?length_take; [|lia]. simpl.
    destruct (decide (k ≤ length xs)).
    + by rewrite Nat.min_l // Nat.sub_diag drop_0.
    + rewrite (nil_length_inv (pctx_bset K (drop _ xs) o fb));
        [|rewrite pctx_bset_length (drop_ge xs) //; lia].
      by rewrite drop_nil.
  Qed.

  (** The metadata of a value does not depend on the bytes recorded in boxes and unions. *)
  Lemma syn_pmeta_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb : syn_pmeta (pctx_bset K x o fb) = syn_pmeta x.
  Proof.
    induction K in x |- *; try done; try (apply (f_equal PMLen), pctx_bset_length; done).
    - destruct u; [|done].
      change (default PMThin (last (fields_pmeta (pctx_bset (GPField L true lb K la) x o fb))) =
        default PMThin (last (fields_pmeta x))).
      destruct (papp_ex x) as (xb & [x0 xa] & ->). rewrite /= papp_sepl papp_sepr /=.
      rewrite !fields_pmeta_app !fields_pmeta_cons !last_app !last_cons.
      destruct (last (fields_pmeta xa)); [done|]. simpl. by rewrite IHK.
    - simpl. by apply IHK.
  Qed.

  (** The masks, offsets and slots do not depend on the bytes recorded in boxes and unions. *)
  Lemma pctx_hole_offset_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb : pctx_hole_offset K (pctx_bset K x o fb) = pctx_hole_offset K x.
  Proof.
    induction K in x |- *; try (cbn [pctx_hole_offset]; rewrite syn_pmeta_bset); simpl; try done.
    - by rewrite papp_sepr /= IHK.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [y|] eqn:Hy; [|by rewrite Hy].
      by rewrite psum_proj_pinj IHK.
    - by px_len_fix; rewrite take_concat_bset IHK.
    - px_len_fix; rewrite drop_concat_bset IHK. f_equal.
    - destruct x as [|y ys]; [done|]. by rewrite /= IHK.
    - by rewrite array_to_list_parray parray_to_list_set ?IHK // ?pctx_bset_length ?length_array_to_list.
    - rewrite /union_get. destruct (x.2 -!! i) as [y|] eqn:Hy; [|by rewrite Hy].
      rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄))) /=. by rewrite IHK.
    - case_decide; [by rewrite parray_set_array_to_list IHK|done].
    - destruct (decide (px_len px 0 < length x)) as [Hk|Hk].
      + by rewrite nth_list_insert // IHK.
      + rewrite list_insert_ge //. by apply Nat.nlt_ge.
  Qed.

  Lemma drop_concat_bset_l {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (xs: list (~~𝔄)) k o fb :
    drop k (pctx_bset K (take k xs) o fb ++ drop k xs) = drop k xs.
  Proof.
    destruct (decide (k ≤ length xs)).
    - rewrite drop_app_length' //. rewrite pctx_bset_length length_take. symmetry. by apply Nat.min_l.
    - rewrite (drop_ge xs); [|lia]. rewrite app_nil_r drop_ge //.
      rewrite pctx_bset_length length_take. apply Nat.le_min_l.
  Qed.
  Lemma take_concat_bset_r {𝔅 𝔄} (K: pctx 𝔅 (sliceₛ 𝔄)) (xs: list (~~𝔄)) k o fb :
    take k (take k xs ++ pctx_bset K (drop k xs) o fb) = take k xs.
  Proof.
    destruct (decide (k ≤ length xs)).
    - rewrite take_app_length' //. rewrite length_take. lia.
    - rewrite (drop_ge xs); [|lia]. rewrite (nil_length_inv (pctx_bset K [] o fb)).
      + rewrite app_nil_r take_take. f_equal. lia.
      + by rewrite pctx_bset_length.
  Qed.

  Lemma pctx_rfn_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb ζm q r : pctx_swf K →
    (∀ n π, prfn_bmask (pctx_rfn K (pctx_bset K x o fb) ζm q r) n π =
      prfn_bmask (pctx_rfn K x ζm q r) n π) ∧
    prfn_pmeta (pctx_rfn K (pctx_bset K x o fb) ζm q r) = prfn_pmeta (pctx_rfn K x ζm q r).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in r, x, ζm, q |- *; intros Hsw; simpl in Hsw;
      try (by split).
    - (* a field *)
      destruct (IH (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r Hsw) as [IHa IHb].
      cbn [pctx_rfn pctx_bset]. rewrite papp_sepl papp_sepr /=.
      have Hs : fslot u (pctx_rfn K (pctx_bset K (phd (psepr x)) o fb) ζm (fcode (length 𝔄lb) ++ q) r) =
        fslot u (pctx_rfn K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) r).
      { rewrite /fslot. destruct u; [|done]. rewrite /syn_vmty. f_equal. f_equal. exact IHb. }
      split.
      + intros n π. cbn [prfn_bmask]. rewrite !pmap_app /= !plist_to_list_app_cons.
        rewrite Hs. f_equal. f_equal; last (f_equal; f_equal; apply IHa).
        f_equal. rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons. by rewrite IHb.
      + rewrite !prfn_pmeta_gstruct !prfns_pmeta_app !prfns_pmeta_cons. by rewrite IHb.
    - (* a sum *)
      cbn [pctx_rfn pctx_bset]. destruct (psum_proj i x) as [y|] eqn:Hy; last first. { by rewrite Hy. }
      rewrite psum_proj_pinj.
      destruct (IH y ζm (false :: q) r Hsw) as [IHa IHb]. split.
      + intros n π. rewrite !prfn_bmask_sum. by rewrite IHa.
      + by rewrite !prfn_pmeta_sized.
    - (* left part of a slice *)
      destruct Hsw as (Hs & _ & Hsw). cbn [pctx_rfn pctx_bset].
      px_len_fix; rewrite take_concat_bset drop_concat_bset_l.
      destruct (IH (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r Hsw) as [IHa IHb].
      destruct (pctx_rfn_slen K (take (px_len px (length x)) x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (pctx_bset K (take (px_len px (length x)) x) o fb) ζm (fcode 0 ++ q) r Hs Hsw)
        as [E1' L1'].
      rewrite pctx_bset_length in L1'. rewrite E1 E1' in IHa. rewrite E1 E1' in IHb.
      set es1 := prfn_list (pctx_rfn K (take (px_len px (length x)) x) _ _ r) in IHa IHb L1 |- *.
      set es1' := prfn_list (pctx_rfn K (pctx_bset K (take (px_len px (length x)) x) o fb) _ _ r) in IHa IHb L1' |- *.
      split.
      + intros n π. rewrite !prfn_bmask_slice (smask_app_l es1 es1'); [|by rewrite L1 L1'].
        rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_l //.
      + rewrite !prfn_pmeta_slice !length_app L1 L1'. done.
    - (* right part of a slice *)
      destruct Hsw as (_ & Hs & Hsw). cbn [pctx_rfn pctx_bset].
      px_len_fix; rewrite take_concat_bset_r drop_concat_bset.
      destruct (IH (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r Hsw) as [IHa IHb].
      destruct (pctx_rfn_slen K (drop (px_len px (length x)) x) ζm (fcode 1 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (pctx_bset K (drop (px_len px (length x)) x) o fb) ζm (fcode 1 ++ q) r Hs Hsw)
        as [E1' L1'].
      rewrite pctx_bset_length in L1'. rewrite E1 E1' in IHa. rewrite E1 E1' in IHb.
      set es2 := prfn_list (pctx_rfn K (drop (px_len px (length x)) x) _ _ r) in IHa IHb L1 |- *.
      set es2' := prfn_list (pctx_rfn K (pctx_bset K (drop (px_len px (length x)) x) o fb) _ _ r) in IHa IHb L1' |- *.
      split.
      + intros n π. rewrite !prfn_bmask_slice (smask_app_r _ es2 es2'); [|by rewrite L1 L1'].
        rewrite -!prfn_bmask_slice IHa prfn_bmask_slice -smask_app_r //.
      + rewrite !prfn_pmeta_slice !length_app L1 L1'. done.
    - (* the element of a slice of one element *)
      destruct x as [|x0 xs]; [by split|]. cbn [pctx_rfn pctx_bset].
      destruct (IH x0 ζm (fcode 0 ++ q) r Hsw) as [IHa IHb]. split.
      + intros n π. rewrite !prfn_bmask_slice.
        rewrite /smask !imap_cons /= /fill_fields /= -!/(fill_fields _ _). by rewrite IHa.
      + by rewrite !prfn_pmeta_slice /= !length_fmap.
    - (* the slice place of an array *)
      destruct Hsw as [Hs Hsw]. cbn [pctx_rfn pctx_bset].
      rewrite !array_to_list_parray parray_to_list_set; [|by rewrite pctx_bset_length length_array_to_list].
      rewrite -!array_to_list_parray.
      destruct (IH (array_to_list x) ζm (fcode 0 ++ q) r Hsw) as [IHa IHb].
      destruct (pctx_rfn_slen K (array_to_list x) ζm (fcode 0 ++ q) r Hs Hsw) as [E1 L1].
      destruct (pctx_rfn_slen K (pctx_bset K (array_to_list x) o fb) ζm (fcode 0 ++ q) r Hs Hsw)
        as [E1' L1'].
      rewrite pctx_bset_length length_array_to_list in L1'. rewrite length_array_to_list in L1.
      rewrite E1 E1' in IHa.
      set es := prfn_list (pctx_rfn K (array_to_list x) _ _ r) in IHa L1 |- *.
      set es' := prfn_list (pctx_rfn K (pctx_bset K (array_to_list x) o fb) _ _ r) in IHa L1' |- *.
      split.
      + intros n π. rewrite !prfn_bmask_array //. rewrite -!prfn_bmask_slice. apply IHa.
      + by rewrite !prfn_pmeta_sized.
    - (* a union field *)
      cbn [pctx_rfn pctx_bset].
      destruct (x.2 -!! i) as [y|] eqn:Hy; try rewrite Hy; [|by split].
      cbn [fst snd]. rewrite (upat_p_union_put i x (pctx_bset K y o fb)); [|by rewrite Hy].
      rewrite /union_get (pset_lookup (F:=λ 𝔄, option (~~𝔄))) Hy. cbn [default fst snd].
      destruct (IH y ζm (fcode i ++ q) r Hsw) as [IHa IHb].
      case_decide; [|by split]. split.
      + intros n π. rewrite uentries_rfn_pset. cbn [prfn_bmask snd]. apply popt_fold_offset_ext_l=> j.
        destruct (decide (j = i)) as [->|Hj].
        * rewrite !(pset_lookup (F:=λ 𝔅, option (prfn 𝔅))). intros o' acc. by rewrite IHa.
        * rewrite !(pset_lookup_ne (F:=λ 𝔅, option (prfn 𝔅))) //.
          destruct (uentries_rfn os ζm q x.2 -!! j); [|done]. done.
      + by rewrite !prfn_pmeta_sized.
    - by apply IH.
    - (* a part seen as an array *)
      cbn [pctx_rfn pctx_bset]. case_decide as Hl; [|by split].
      rewrite parray_set_array_to_list !arr_rfn_len ?length_array_to_list //.
      destruct (IH (parray_set ka wa x) ζm (fcode 0 ++ q) r Hsw) as [IHa IHb]. split.
      + intros n π. rewrite !prfn_bmask_slice.
        set R1 := pctx_rfn K (pctx_bset K _ o fb) _ _ r. set R0 := pctx_rfn K (parray_set _ _ _) _ _ r.
        rewrite (smask_ext (arr_split R1)) (smask_ext (arr_split R0)) !length_arr_split
          !smask_arr_split /R1 /R0 IHa //.
      + by rewrite !prfn_pmeta_slice !length_arr_split.
    - (* the focused element of a slice *)
      cbn [pctx_rfn pctx_bset].
      destruct (decide (px_len px 0 < length x)) as [Hk|Hk]; last first.
      { rewrite list_insert_ge; [by split|by apply Nat.nlt_ge]. }
      destruct (IH (nth (px_len px 0) x w) ζm (fcode (px_len px 0) ++ q) r Hsw) as [IHa IHb].
      rewrite imap_list_insert. split.
      + intros n π. rewrite !prfn_bmask_slice. erewrite smask_insert; last first.
        { rewrite list_lookup_imap (nth_lookup_lt x _ w Hk) /=. done. }
        cbv beta. rewrite !decide_True // IHa. apply smask_insert_self.
        rewrite list_lookup_imap (nth_lookup_lt x _ w Hk) /= decide_True //.
      + by rewrite !prfn_pmeta_slice length_insert.
  Qed.

  (** The bytes recorded above the hole are not read by the exclusive bytes of the frame. *)
  Lemma pctx_svexcl_bset {𝔅 𝔄} m (K: pctx 𝔅 𝔄) x o fb ζm q Xh :
    pctx_svexcl m K (pctx_bset K x o fb) ζm q Xh = pctx_svexcl m K x ζm q Xh.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in m, x, q |- *;
      cbn [pctx_svexcl pctx_bset]; try done.
    - rewrite papp_sepl papp_sepr /=. by rewrite IH.
    - destruct (psum_proj i x) as [y|] eqn:Hy; [|by rewrite Hy]. rewrite psum_proj_pinj. by rewrite IH.
    - px_len_fix. rewrite take_concat_bset drop_concat_bset_l. destruct m; by rewrite IH.
    - px_len_fix. rewrite take_concat_bset_r drop_concat_bset. destruct m; by rewrite IH.
    - destruct x as [|x0 xs]; [done|]. simpl. by rewrite IH.
    - rewrite !array_to_list_parray parray_to_list_set; [|by rewrite pctx_bset_length length_array_to_list].
      rewrite -!array_to_list_parray. by rewrite IH.
    - destruct (x.2 -!! i) as [y|] eqn:Hy; [|by rewrite Hy]. cbn [fst snd].
      rewrite (pset_lookup (F:=λ 𝔄, option (~~𝔄))) ults_vexcl_insert_uentries_pset. by rewrite IH.
    - case_match; [|done]. rewrite parray_set_array_to_list. apply IH.
    - destruct (decide (px_len px 0 < length x)) as [Hk|Hk]; last first.
      { rewrite list_insert_ge; [done|by apply Nat.nlt_ge]. }
      have Hnth : nth (px_len px 0) (<[px_len px 0 := pctx_bset K (nth (px_len px 0) x w) o fb]> x) w =
        pctx_bset K (nth (px_len px 0) x w) o fb by apply nth_lookup_Some, list_lookup_insert.
      rewrite Hnth IH. destruct m; [|done]. f_equal. f_equal. apply list_fmap_ext=> ? j _.
      case_decide; [done|]. by rewrite list_lookup_insert_ne.
  Qed.

  Lemma uf_vexcl_bset {𝔅 𝔄l} (os: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) i (K: pctx 𝔅 (𝔄l !!ₗ i)) xs y o fb ζm q Xh :
    uf_vexcl os i K (pset xs i (Some (pctx_bset K y o fb))) (pctx_bset K y o fb) ζm q Xh = uf_vexcl os i K xs y ζm q Xh.
  Proof. by rewrite /uf_vexcl ults_vexcl_insert_uentries_pset /pctx_vexcl pctx_svexcl_bset. Qed.

  Lemma pctx_in_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb :
    pctx_in K x → pctx_in K (pctx_bset K x o fb).
  Proof.
    induction K in x |- *; simpl; try done.
    - intros. rewrite papp_sepr /=. by apply IHK.
    - intros. by apply IHK.
    - destruct (psum_proj _ x); [|done]. intros. rewrite psum_proj_pinj. by apply IHK.
    - intros. rewrite uniq_bor_current_set. by apply IHK.
    - intros. rewrite uniq_bor_current_set. by apply IHK.
    - intros (Hp & Hk & Hs & Hl & Hin). px_len_fix. rewrite take_concat_bset.
      split_and!; try done. by apply IHK.
    - intros (Hp & Hk & Hl & Hs & Hin). px_len_fix. rewrite drop_concat_bset.
      split_and!; try done. by apply IHK.
    - destruct x as [|z zs]; [done|]. intros [Hl Hin]. split; [done|]. by apply IHK.
    - intros [Hs Hin]. split; [done|].
      rewrite array_to_list_parray parray_to_list_set; [by apply IHK|].
      by rewrite pctx_bset_length length_array_to_list.
    - intros (Hp & Hin). destruct (x.2 -!! _) as [z|] eqn:Hz; [|done].
      split.
      + rewrite -Hp. exact (upat_p_union_put _ x _ (mk_is_Some _ _ Hz)).
      + rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄))). by apply IHK.
    - intros. by apply IHK.
    - intros [Hl Hin]. rewrite decide_True // length_array_to_list parray_set_array_to_list.
      split; [done|by apply IHK].
    - intros (Hp & Hk & Hin). rewrite length_insert nth_list_insert //.
      split_and!; [done|done|by apply IHK].
  Qed.

  Lemma pctx_svexcl_xset {𝔅 𝔄} m (K: pctx 𝔅 𝔄) x ob ζm q Xh :
    pctx_svexcl m K (match ob with Some fb => pctx_bset K x 0 fb | None => x end) ζm q Xh = pctx_svexcl m K x ζm q Xh.
  Proof. destruct ob; [apply pctx_svexcl_bset|done]. Qed.
End bmask_bset.

(** * The pins of the boxes and unions after a change of the hole *)

Lemma lookup_inserts_gen {A} o (k l: list A) p :
  list_inserts o k l !! p =
    if decide (o ≤ p < o + length k) then (if decide (p < length l) then k !! (p - o) else None)
    else l !! p.
Proof.
  case_decide; [|by rewrite list_lookup_inserts_out].
  case_decide; [by rewrite list_lookup_inserts|].
  apply lookup_ge_None_2. rewrite length_inserts. lia.
Qed.

(** The mask [mk'] includes the prophetic positions of [mk]. *)
Definition bmask_incl (mk mk': list (option fbyte)) : Prop :=
  ∀ j b, mk !! j = Some (Some b) → ∃ b', mk' !! j = Some (Some b').

Lemma bmask_incl_refl mk : bmask_incl mk mk.
Proof. intros j b ->. by exists b. Qed.

(** The box pin after a write of [fb] at [h]. *)
Lemma bpin_write h (M Mh': list (option fbyte)) bs fb :
  length M = length bs → length Mh' = length fb → h + length fb ≤ length bs →
  list_inserts h (bover Mh' fb) (bover M bs) = bover (list_inserts h Mh' M) (list_inserts h fb bs).
Proof.
  intros HM Hh Hb. apply list_eq=> p. rewrite !lookup_bover !lookup_inserts_gen !length_bover.
  destruct (decide (h ≤ p < h + length fb)) as [Hp|Hp].
  - rewrite !decide_True; [|lia..]. by rewrite lookup_bover.
  - rewrite !decide_False; [|lia..]. by rewrite lookup_bover.
Qed.

(** The box pin after a change of the hole that keeps its bytes, but for the new prophetic
    positions. *)
Lemma bpin_keep h (M Mh Mh': list (option fbyte)) bs :
  length M = length bs → h + length Mh ≤ length bs → length Mh' = length Mh →
  list_inserts h Mh M = M → bmask_incl Mh Mh' →
  list_inserts h (bover Mh' (list_slice h (length Mh) (bover M bs))) (bover M bs) =
    bover (list_inserts h Mh' M) bs.
Proof.
  intros HM Hb Hl HMh Hi. apply list_eq=> p.
  rewrite !lookup_inserts_gen !length_bover lookup_bover.
  rewrite /list_slice length_take length_drop length_bover Nat.min_l; [|lia].
  destruct (decide (h ≤ p < h + length Mh)) as [Hp|Hp].
  - rewrite !decide_True; [|lia..].
    rewrite lookup_bover lookup_take; [|lia]. rewrite lookup_drop lookup_bover.
    replace (h + (p - h)) with p by lia.
    destruct (bs !! p) as [b|] eqn:Eb; [|exfalso; apply lookup_ge_None_1 in Eb; lia]. simpl.
    have EM : M !! p = Mh !! (p - h).
    { rewrite -HMh lookup_inserts_gen decide_True; [|lia]. rewrite decide_True //. lia. }
    rewrite EM (list_lookup_inserts M h Mh' p); [|lia|lia].
    destruct (Mh' !! (p - h)) as [[b'|]|] eqn:E'; simpl; [done| |].
    + destruct (Mh !! (p - h)) as [[b''|]|] eqn:E; simpl; [|done|done].
      destruct (Hi _ _ E) as [? E2]. by rewrite E' in E2.
    + apply lookup_ge_None_1 in E'. lia.
  - rewrite !lookup_bover (list_lookup_inserts_out h Mh' M p); [done|lia].

Qed.

(** The chunks of a union, as a function of the positions of its chunks. *)
Definition chunks_map (chs: list (nat * nat)) (rc: list (list fbyte)) (F: nat → fbyte → fbyte)
    : list (list fbyte) :=
  imap (λ k c, match chs !! k with
    | Some ch => imap (λ j b, F (ch.1 + j) b) c
    | None => c
    end) rc.

Definition mf_at (o: nat) (fb: list fbyte) (p: nat) (b: fbyte) : fbyte :=
  if decide (o ≤ p < o + length fb) then default b (fb !! (p - o)) else b.
Definition uf_at (o: nat) (mk: list (option fbyte)) (p: nat) (b: fbyte) : fbyte :=
  if decide (o ≤ p) then default b (mjoin (mk !! (p - o))) else b.

Lemma uover_chunks_map chs rc o mk : uover chs rc o mk = chunks_map chs rc (uf_at o mk).
Proof. done. Qed.

Lemma union_merge_at_chunks_map chs rc o fb :
  length rc ≤ length chs → union_merge_at chs rc o fb = chunks_map chs rc (mf_at o fb).
Proof.
  intros Hl. apply list_eq=> k. rewrite /union_merge_at /chunks_map lookup_zip_with list_lookup_imap.
  destruct (rc !! k) as [c|] eqn:Ec; last first.
  { destruct (chs !! k); done. }
  destruct (chs !! k) as [ch|] eqn:Ech; [done|].
  apply lookup_lt_Some in Ec. apply lookup_ge_None_1 in Ech. lia.
Qed.

Lemma chunks_map_ext chs rc F G :
  (∀ k ch c j b, chs !! k = Some ch → rc !! k = Some c → c !! j = Some b →
     F (ch.1 + j) b = G (ch.1 + j) b) →
  chunks_map chs rc F = chunks_map chs rc G.
Proof.
  intros H. apply imap_ext=> k c Hc. destruct (chs !! k) as [ch|] eqn:Ech; [|done].
  apply imap_ext=> j b Hb. by eapply H.
Qed.


Lemma chunks_map_compose chs rc F G :
  chunks_map chs (chunks_map chs rc G) F = chunks_map chs rc (λ p b, F p (G p b)).
Proof.
  apply list_eq=> k. rewrite /chunks_map !list_lookup_imap.
  destruct (rc !! k) as [c|]; [|done]. simpl. f_equal.
  destruct (chs !! k) as [ch|]; [|done]. apply list_eq=> j. rewrite !list_lookup_imap.
  destruct (c !! j); done.
Qed.

Lemma length_chunks_map chs rc F : length (chunks_map chs rc F) = length rc.
Proof. apply length_imap. Qed.

(** * The marks of the boxes and unions after a change of the hole *)

Lemma bmark_ok_spec mk bs :
  bmark_ok mk bs ↔ ∀ p b, mk !! p = Some (Some b) → p < length bs → bs !! p = Some b.
Proof.
  rewrite /bmark_ok. split.
  - intros H p b Hp Hl. destruct (bs !! p) as [c|] eqn:Ec; [|apply lookup_ge_None_1 in Ec; lia].
    have Hp' : bover mk bs !! p = bs !! p by rewrite H.
    rewrite lookup_bover Ec Hp /= in Hp'. done.
  - intros H. apply list_eq=> p. rewrite lookup_bover.
    destruct (bs !! p) as [c|] eqn:Ec; [|done]. simpl.
    destruct (mk !! p) as [[b|]|] eqn:Em; simpl; [|done|done].
    have Hb := H p b Em ltac:(by eapply lookup_lt_Some). rewrite Ec in Hb. by simplify_eq.
Qed.

(** The new marks [mk'] of a hole that keeps the recorded bytes: at each marked position, the
    old marks [mk] of the hole, or a position without byte prophecy in its mask [M] (whose
    recorded byte is the byte of its tree [B]). *)
Definition rmarks_keep (M mk mk': list (option fbyte)) (B: list fbyte) : Prop :=
  ∀ j b, mk' !! j = Some (Some b) → mk !! j = Some (Some b) ∨ (M !! j = Some None ∧ B !! j = Some b).

Lemma rmarks_keep_refl M mk B : rmarks_keep M mk mk B.
Proof. intros j b H. by left. Qed.
Lemma rmarks_keep_none M mk n B : rmarks_keep M mk (replicate n None) B.
Proof. intros j b H. apply lookup_replicate in H as [? _]. done. Qed.

(** The condition on the marks of a new hole (of mask [M], marks [mk], bytes [B]; new marks
    [mk']): keep the recorded bytes ([ob = None], [rmarks_keep]) or write [fb] ([ob = Some fb]:
    the new marks agree with [fb]). *)
Definition hole_rpin_at (ob: option (list fbyte)) (M mk mk': list (option fbyte)) (B: list fbyte)
    : Prop :=
  match ob with
  | Some fb => bmark_ok mk' fb
  | None => rmarks_keep M mk mk' B
  end.

Lemma lookup_inserts_in {A} h (k l: list A) p :
  h ≤ p < h + length k → p < length l → list_inserts h k l !! p = k !! (p - h).
Proof. intros. rewrite lookup_inserts_gen decide_True // decide_True //. Qed.

(** The second pin of a box after a change of the hole at [h] of its region: [B] the bytes of
    the region tree ([bover Mr bs]), [Mk] its marks, [Bh], [Mh], [Mkh] the bytes, mask and
    marks of the old hole, [Mkh'] the marks of the new one. *)
Lemma bmark_change h ob (bs B: list fbyte) (Mr Mk: list (option fbyte)) (Bh: list fbyte)
    (Mh Mkh Mkh': list (option fbyte)) :
  B = bover Mr bs → bmark_ok Mk bs → length Mr = length bs → length Mk = length bs →
  h + length Bh ≤ length bs → list_inserts h Bh B = B → list_inserts h Mh Mr = Mr →
  list_inserts h Mkh Mk = Mk → length Mh = length Bh → length Mkh = length Bh →
  length Mkh' = length Bh → (∀ fb, ob = Some fb → length fb = length Bh) →
  hole_rpin_at ob Mh Mkh Mkh' Bh →
  bmark_ok (list_inserts h Mkh' Mk) (match ob with Some fb => list_inserts h fb bs | None => bs end).
Proof.
  intros HB Hm HMr HMk Hb HBs HMs HKs HlMh HlK HlK' Hfb Hc.
  rewrite bmark_ok_spec in Hm. apply bmark_ok_spec=> p b Hp Hlp.
  have Hlbs : p < length bs by destruct ob; rewrite ?length_inserts in Hlp.
  rewrite lookup_inserts_gen in Hp. case_decide as Hin.
  - rewrite decide_True in Hp; [|lia]. destruct ob as [fb|].
    + rewrite lookup_inserts_in; [|rewrite (Hfb fb eq_refl); lia|done].
      rewrite /hole_rpin_at bmark_ok_spec in Hc. apply Hc; [done|]. rewrite (Hfb fb eq_refl). lia.
    + destruct (Hc _ _ Hp) as [Ho|[HM HBh]].
      * apply Hm; [|done]. rewrite -HKs lookup_inserts_in //; lia.
      * have E1 : Mr !! p = Some None by rewrite -HMs lookup_inserts_in //; lia.
        have E2 : B !! p = Some b.
        { rewrite -HBs lookup_inserts_in //; [lia|rewrite HB length_bover; lia]. }
        rewrite HB lookup_bover E1 in E2. destruct (bs !! p); [done|]. done.
  - have E : Mk !! p = Some (Some b) by rewrite -Hp.
    destruct ob as [fb|]; [|by apply Hm].
    rewrite list_lookup_inserts_out; [|rewrite (Hfb fb eq_refl); lia]. by apply Hm.
Qed.

Lemma chunks_map_id chs rc : chunks_map chs rc (λ _ b, b) = rc.
Proof.
  apply list_eq=> k. rewrite /chunks_map list_lookup_imap. destruct (rc !! k) as [c|]; [|done].
  simpl. f_equal. destruct (chs !! k); [|done]. rewrite -{2}(list_fmap_id c).
  apply list_eq=> j. rewrite list_lookup_imap list_lookup_fmap. by destruct (c !! j).
Qed.

(** * The fits of the hole, from the validity of the range of the region *)

Lemma tstruct_fields_disj L 𝔄l 𝔗 (x: ~~(gstructₛ L true (𝔄l ++ [𝔗]))) :
  fields_disjoint (zip (tstruct_goffsets L (𝔄l ++ [𝔗]) (syn_pmeta x)) ((syn_mty <$> 𝔄l) ++ [syn_vmty (plast x)])).
Proof.
  have Hwf := syn_vmty_wf x. rewrite syn_vmty_tstruct in Hwf.
  rewrite tstruct_goffsets_snoc (syn_pmeta_tstruct x) tail_align_vmty.
  by apply mty_wf_tuple_inv in Hwf as (? & _ & _).
Qed.

Lemma vmty_valid_size {𝔄} (x: ~~𝔄) l :
  ptr_valid_range l (mty_size (syn_vmty x)) → mty_size (syn_vmty x) = syn_vbsize x.
Proof.
  destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
  { rewrite syn_vmty_sized // syn_vbsize_sized //. }
  destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[m ->]|[(H & 𝔄l & ->)|[[m ->]|[𝔐 ->]]]]]; intros Hv; [|done|done|done|done].
  destruct (decide (syn_sized 𝔅)) as [H𝔅|H𝔅].
  + by rewrite syn_vmty_slice // mty_size_array.
  + exfalso. apply (syn_sized_slice 𝔅). apply (ptr_valid_range_sized l).
    move: Hv. rewrite /syn_vmty /syn_bsize /syn_mty /syn_sized /= in H𝔅 |- *.
    by destruct (syn_meta 𝔅).
Qed.

Section hfits_valid.
  Context `{!typeG Σ}.

  Lemma fslot_sized_list {𝔄l} u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) :
    Forall (λ X, syn_sized X) 𝔄l →
    plist_to_list (pmap (G:=λ _, nat) (λ X r, fslot u r) rs) = syn_bsize <$> 𝔄l.
  Proof.
    induction 𝔄l as [|X 𝔄l IH]; [done|]. destruct rs as [r rs]. intros [Hs Hl]%Forall_cons.
    rewrite /= IH //. f_equal. rewrite /fslot. destruct u; [|done].
    rewrite syn_vmty_sized; [done|]. done.
  Qed.

  (** The fields before the hole field of a struct at a valid range are sized and disjoint from
      it. *)
  Lemma gstruct_hole_disj L u 𝔄lb 𝔄 𝔄la (x: ~~(gstructₛ L u (𝔄lb ++ 𝔄 :: 𝔄la))) l :
    ptr_valid_range l (syn_vbsize x) →
    Forall (λ X, syn_sized X) 𝔄lb ∧
    struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) +
      (if u then mty_size (syn_vmty (phd (psepr x))) else syn_bsize 𝔄) ≤ syn_vbsize x ∧
    ∀ j o' s', j < length 𝔄lb → zip (struct_goffsets L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x)) (syn_bsize <$> 𝔄lb) !! j = Some (o', s') →
      o' + s' ≤ struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) ∨
      struct_goffset L u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta x) (length 𝔄lb) +
        (if u then mty_size (syn_vmty (phd (psepr x))) else syn_bsize 𝔄) ≤ o'.
  Proof.
    intros Hl. destruct u; last first.
    { (* without a tail *)
      have Hd := struct_fields_disjoint L (𝔄lb ++ 𝔄 :: 𝔄la).
      have Hb := struct_fields_bounds L (𝔄lb ++ 𝔄 :: 𝔄la).
      have Hj : ∀ j X, (𝔄lb ++ 𝔄 :: 𝔄la) !! j = Some X →
          struct_fields L (𝔄lb ++ 𝔄 :: 𝔄la) !! j = Some (struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) j, syn_mty X).
      { intros j X HX. rewrite /struct_fields lookup_zip_with struct_offset_lookup;
          [|by eapply lookup_lt_Some]. by rewrite /= list_lookup_fmap HX. }
      split; [|split].
      - apply Forall_lookup=> j X HX.
        apply (ptr_valid_range_sized (l +ₗ struct_offset L (𝔄lb ++ 𝔄 :: 𝔄la) j)).
        eapply ptr_valid_range_shift; [exact Hl|].
        have := Forall_lookup_1 _ _ _ _ Hb (Hj j X ltac:(by rewrite lookup_app_l; [|eapply lookup_lt_Some])).
        done.
      - have := Forall_lookup_1 _ _ _ _ Hb (Hj (length 𝔄lb) 𝔄 ltac:(by rewrite list_lookup_middle)).
        by intros H.
      - intros j o' s' Hjl Hz. rewrite lookup_zip_with list_lookup_fmap in Hz.
        destruct (𝔄lb !! j) as [X|] eqn:HX; [|apply lookup_ge_None_1 in HX; lia].
        rewrite /struct_goffsets struct_offset_lookup in Hz; [|rewrite length_app /=; lia].
        simpl in Hz. injection Hz as <- <-.
        have := Hd j (length 𝔄lb) _ _ _ _ ltac:(lia)
          (Hj j X ltac:(by rewrite lookup_app_l)) (Hj (length 𝔄lb) 𝔄 ltac:(by rewrite list_lookup_middle)).
        rewrite /struct_goffset. done. }
    destruct 𝔄la as [|𝔅 𝔄la'].
    - (* the tail *)
      have Hb := tstruct_fields_vbound L 𝔄lb 𝔄 x. have Hd := tstruct_fields_disj L 𝔄lb 𝔄 x.
      have Hlen : length (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x)) = S (length 𝔄lb).
      { have := length_struct_goffsets L true (𝔄lb ++ [𝔄]) (syn_pmeta x). rewrite length_app /=. lia. }
      have Hj : ∀ j X, 𝔄lb !! j = Some X → ∃ o, tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x) !! j = Some o ∧
          zip (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x)) ((syn_mty <$> 𝔄lb) ++ [syn_vmty (plast x)]) !! j =
            Some (o, syn_mty X).
      { intros j X HX. have [o Ho] : is_Some (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x) !! j).
        { apply lookup_lt_is_Some. apply lookup_lt_Some in HX. lia. }
        exists o. split; [done|]. rewrite lookup_zip_with Ho /= lookup_app_l;
          [|rewrite length_fmap; by eapply lookup_lt_Some]. by rewrite list_lookup_fmap HX. }
      have [ok Hok] : is_Some (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x) !! length 𝔄lb).
      { apply lookup_lt_is_Some. lia. }
      have Hk : zip (tstruct_goffsets L (𝔄lb ++ [𝔄]) (syn_pmeta x)) ((syn_mty <$> 𝔄lb) ++ [syn_vmty (plast x)]) !!
          length 𝔄lb = Some (ok, syn_vmty (plast x)).
      { rewrite lookup_zip_with Hok /= lookup_app_r; [|by rewrite length_fmap].
        by rewrite length_fmap Nat.sub_diag. }
      split; [|split].
      + apply Forall_lookup=> j X HX. destruct (Hj j X HX) as (o & Ho & Hz).
        apply (ptr_valid_range_sized (l +ₗ o)). eapply ptr_valid_range_shift; [exact Hl|].
        have := Forall_lookup_1 _ _ _ _ Hb Hz. done.
      + have := Forall_lookup_1 _ _ _ _ Hb Hk. rewrite /struct_goffset /= Hok. done.
      + intros j o' s' Hjl Hz. rewrite lookup_zip_with list_lookup_fmap in Hz.
        destruct (𝔄lb !! j) as [X|] eqn:HX; [|apply lookup_ge_None_1 in HX; lia].
        destruct (Hj j X HX) as (o & Ho & Hzj).
        rewrite /struct_goffsets Ho /= in Hz. injection Hz as <- <-.
        have := Hd j (length 𝔄lb) _ _ _ _ ltac:(lia) Hzj Hk.
        rewrite /struct_goffset /= Hok /=. done.
    - (* a head field: sized, at the static layout of the head *)
      have Hs : syn_sized 𝔄.
      { eapply ptr_valid_range_sized. by apply (tstruct_head_vbound L 𝔄lb 𝔄 (𝔅 :: 𝔄la') x l). }
      rewrite (syn_vmty_sized (phd (psepr x))) //.
      have Hne : 𝔅 :: 𝔄la' ≠ [] by done.
      destruct (exists_last Hne) as (𝔄m & 𝔗 & Heq).
      have E : 𝔄lb ++ 𝔄 :: 𝔅 :: 𝔄la' = (𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗] by rewrite Heq -app_assoc.
      clear Hs. revert x Hl. rewrite E. intros x Hl.
      have Hb := tstruct_fields_vbound L (𝔄lb ++ 𝔄 :: 𝔄m) 𝔗 x.
      have Hd := tstruct_fields_disj L (𝔄lb ++ 𝔄 :: 𝔄m) 𝔗 x.
      have Hlen : length (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x)) = S (length (𝔄lb ++ 𝔄 :: 𝔄m)).
      { have := length_struct_goffsets L true ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x). rewrite !length_app /=. lia. }
      have Hj : ∀ j X, (𝔄lb ++ 𝔄 :: 𝔄m) !! j = Some X →
          ∃ o, tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x) !! j = Some o ∧
          zip (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x))
            ((syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄m) ++ [syn_vmty (plast x)]) !! j = Some (o, syn_mty X).
      { intros j X HX. have [o Ho] : is_Some (tstruct_goffsets L ((𝔄lb ++ 𝔄 :: 𝔄m) ++ [𝔗]) (syn_pmeta x) !! j).
        { apply lookup_lt_is_Some. apply lookup_lt_Some in HX. rewrite Hlen. lia. }
        exists o. split; [done|]. rewrite lookup_zip_with Ho /= lookup_app_l;
          [|rewrite length_fmap; by eapply lookup_lt_Some]. by rewrite list_lookup_fmap HX. }
      destruct (Hj (length 𝔄lb) 𝔄 ltac:(by rewrite list_lookup_middle)) as (ok & Hok & Hk).
      split; [|split].
      + apply Forall_lookup=> j X HX.
        destruct (Hj j X ltac:(by rewrite lookup_app_l; [|eapply lookup_lt_Some])) as (o & Ho & Hz).
        apply (ptr_valid_range_sized (l +ₗ o)). eapply ptr_valid_range_shift; [exact Hl|].
        have := Forall_lookup_1 _ _ _ _ Hb Hz. done.
      + have := Forall_lookup_1 _ _ _ _ Hb Hk. rewrite /struct_goffset /= Hok. done.
      + intros j o' s' Hjl Hz. rewrite lookup_zip_with list_lookup_fmap in Hz.
        destruct (𝔄lb !! j) as [X|] eqn:HX; [|apply lookup_ge_None_1 in HX; lia].
        destruct (Hj j X ltac:(by rewrite lookup_app_l; [|eapply lookup_lt_Some])) as (o & Ho & Hzj).
        rewrite /struct_goffsets Ho /= in Hz. injection Hz as <- <-.
        have := Hd j (length 𝔄lb) _ _ _ _ ltac:(lia) Hzj Hk.
        rewrite /struct_goffset /= Hok /=. done.
  Qed.

  (** In a region at a valid range, the slot of the hole fits at every node, the hole lies in the
      region, and its slot is its size. *)
  Lemma pctx_hfits_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) x ζm q l :
    pctx_in_region K → pctx_in K x → pctx_swf K → pctx_tpmok K → ptr_valid_range l (syn_vbsize x) →
    pctx_hfits K x ζm q (syn_pmeta (pctx_get K x)) ∧
    pctx_hole_offset K x + syn_vbsize (pctx_get K x) ≤ syn_vbsize x ∧
    pctx_hslot K x (syn_pmeta (pctx_get K x)) (syn_vbsize x) = syn_vbsize (pctx_get K x).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 px w K IH] in x, ζm, q, l |- *;
      intros Hreg Hin Hsw Htp Hl; simpl in Hreg, Hin, Hsw, Htp; try done.
    - (* a field *)
      destruct Htp as [_ Htp]. set y := phd (psepr x).
      destruct (gstruct_hole_disj L u 𝔄lb 𝔄f 𝔄la x l Hl) as (Hsz & Hbd & Hd).
      have Hly := struct_field_vbound L u 𝔄lb 𝔄f 𝔄la x l Hl. fold y in Hly.
      destruct (IH y ζm (fcode (length 𝔄lb) ++ q) _ Hreg Hin Hsw Htp Hly) as (Hf & Hb & Hs).
      have Hrp : pctx_rpmeta K y (syn_pmeta (pctx_get K y)) = syn_pmeta y by apply pctx_rpmeta_get.
      have Hsl : (if u then mty_size (lm_vmty (syn_meta 𝔄f) (pctx_rpmeta K y (syn_pmeta (pctx_get K y))))
          else syn_bsize 𝔄f) = syn_vbsize y.
      { rewrite Hrp. destruct u.
        - apply (vmty_valid_size _ (l +ₗ struct_goffset L true (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb))).
          eapply ptr_valid_range_shift; [exact Hl|]. exact Hbd.
        - rewrite syn_vbsize_sized //. eapply ptr_valid_range_sized, ptr_valid_range_shift; [exact Hl|].
          exact Hbd. }
      have Hsl' : (if u then mty_size (syn_vmty y) else syn_bsize 𝔄f) = syn_vbsize y.
      { rewrite -Hsl Hrp. done. }
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. rewrite Hsl. fold y. rewrite Hs.
      split; [split; [lia|split; [|done]]|split; [|done]].
      + intros j o' s' Hj Hz. rewrite fslot_sized_list in Hz; [|done].
        rewrite -Hsl'. exact (Hd j o' s' Hj Hz).
      + rewrite Hsl' in Hbd. lia.
    - (* a sum *)
      destruct (psum_proj i x) as [y|] eqn:Hy; [|done].
      have Hly : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [exact Hl|]. apply enum_offset_bound. }
      have Hs0 : syn_sized (𝔄l !!ₗ i) by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_vbsize y) by rewrite syn_vbsize_sized.
      destruct (IH y ζm (false :: q) _ Hreg Hin Hsw Htp Hly') as (Hf & Hb & Hs).
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. rewrite /psum_proj_or Hy.
      rewrite -(syn_vbsize_sized y) // Hs. split; [split; [lia|done]|split; [|done]].
      have Hb' : pctx_hole_offset K y + syn_vbsize (pctx_get K y) ≤ syn_bsize (𝔄l !!ₗ i)
        by rewrite -(syn_vbsize_sized y).
      change (syn_vbsize x) with (syn_bsize (enumₛ EL 𝔄l)). rewrite syn_bsize_enum.
      have := enum_offset_bound EL 𝔄l i. lia.
    - (* left part of a slice *)
      destruct Hin as (_ & Hk & Hs & Hsh & Hin). destruct Hsw as (_ & _ & Hsw).
      set y := take (px_len px (length x)) x.
      have Hvx : syn_vbsize (𝔄:=sliceₛ 𝔄s) x = (length x * syn_bsize 𝔄s)%nat by done.
      have Hvy : syn_vbsize (𝔄:=sliceₛ 𝔄s) y = (px_len px (length x) * syn_bsize 𝔄s)%nat.
      { change (length y * syn_bsize 𝔄s = px_len px (length x) * syn_bsize 𝔄s)%nat. by rewrite /y length_take_le. }
      have Hle : px_len px (length x) * syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s by apply Nat.mul_le_mono_r.
      have Hly : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) y).
      { eapply ptr_valid_range_le; [exact Hl|]. rewrite Hvx Hvy. done. }
      destruct (IH y ζm (fcode 0 ++ q) _ Hreg Hin Hsw Htp Hly) as (Hf & Hb & Hs').
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. fold y.
      change (length y * syn_bsize 𝔄s)%nat with (syn_vbsize (𝔄:=sliceₛ 𝔄s) y). rewrite Hs'.
      split; [split; [lia|done]|split; [|done]].
      rewrite Hvx. rewrite Hvy in Hb. lia.
    - (* right part of a slice *)
      destruct Hin as (_ & Hk & Hsh & Hs & Hin). destruct Hsw as (_ & _ & Hsw).
      set y := drop (px_len px (length x)) x.
      have Hvx : syn_vbsize (𝔄:=sliceₛ 𝔄s) x = (length x * syn_bsize 𝔄s)%nat by done.
      have Hvy : syn_vbsize (𝔄:=sliceₛ 𝔄s) y = ((length x - px_len px (length x)) * syn_bsize 𝔄s)%nat.
      { change (length y * syn_bsize 𝔄s = (length x - px_len px (length x)) * syn_bsize 𝔄s)%nat.
        by rewrite /y length_drop. }
      have Hle : px_len px (length x) * syn_bsize 𝔄s + (length x - px_len px (length x)) * syn_bsize 𝔄s ≤
          length x * syn_bsize 𝔄s.
      { rewrite -Nat.mul_add_distr_r. apply Nat.mul_le_mono_r. lia. }
      have Hly : ptr_valid_range (l +ₗ (px_len px (length x) * syn_bsize 𝔄s)%nat) (syn_vbsize (𝔄:=sliceₛ 𝔄s) y).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite Hvx Hvy. done. }
      destruct (IH y ζm (fcode 1 ++ q) _ Hreg Hin Hsw Htp Hly) as (Hf & Hb & Hs').
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. fold y.
      change (length y * syn_bsize 𝔄s)%nat with (syn_vbsize (𝔄:=sliceₛ 𝔄s) y). rewrite Hs'.
      split; [split; [lia|done]|split; [|done]].
      rewrite Hvx. rewrite Hvy in Hb. lia.
    - (* the element of a slice of one element *)
      destruct Hin as [Hlen Hin]. destruct x as [|x0 [|??]]; [done| |done].
      cbn [hd] in Hin |- *.
      have Hly : ptr_valid_range l (syn_bsize 𝔄s) by rewrite /syn_vbsize /= Nat.add_0_r in Hl.
      have Hs0 : syn_sized 𝔄s by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range l (syn_vbsize x0) by rewrite syn_vbsize_sized.
      destruct (IH x0 ζm (fcode 0 ++ q) _ Hreg Hin Hsw Htp Hly') as (Hf & Hb & Hs').
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get hd]. rewrite -(syn_vbsize_sized x0) // Hs'.
      split; [split; [lia|done]|split; [|done]].
      change (syn_vbsize (𝔄:=sliceₛ 𝔄s) [x0]) with (1 * syn_bsize 𝔄s)%nat.
      rewrite (syn_vbsize_sized x0) // in Hb. lia.
    - (* the slice place of an array *)
      destruct Hin as [Hs Hin]. destruct Hsw as [_ Hsw].
      set y := array_to_list x.
      have Hy : syn_vbsize (𝔄:=sliceₛ 𝔄s) y = (na * syn_bsize 𝔄s)%nat by rewrite /syn_vbsize /y length_array_to_list.
      have Hx : syn_vbsize x = (na * syn_bsize 𝔄s)%nat by rewrite syn_vbsize_sized // syn_bsize_array.
      have Hly : ptr_valid_range l (syn_vbsize (𝔄:=sliceₛ 𝔄s) y) by rewrite Hy -Hx.
      destruct (IH y ζm (fcode 0 ++ q) _ Hreg Hin Hsw Htp Hly) as (Hf & Hb & Hs').
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. fold y. rewrite -Hy Hs'.
      split; [split; [lia|done]|split; [|done]]. lia.
    - (* a union field *)
      destruct Hin as (_ & Hin).
      destruct (x.2 -!! i) as [y|] eqn:Hy; try rewrite Hy in Hin; [|done].
      have Hly : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite syn_vbsize_sized // syn_bsize_union.
        apply union_offset_bound. }
      have Hs0 : syn_sized (𝔄l !!ₗ i) by eapply ptr_valid_range_sized.
      have Hly' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_vbsize y) by rewrite syn_vbsize_sized.
      destruct (IH y ζm (fcode i ++ q) _ Hreg Hin Hsw (proj2 Htp) Hly') as (Hf & Hb & Hs).
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. rewrite /union_get Hy.
      cbn [default id]. rewrite -(syn_vbsize_sized y) // Hs. rewrite /id. split; [split; [lia|done]|split; [|done]].
      have Hb' : pctx_hole_offset K y + syn_vbsize (pctx_get K y) ≤ syn_bsize (𝔄l !!ₗ i)
        by rewrite -(syn_vbsize_sized y).
      change (syn_vbsize x) with (syn_bsize (unionₛ UL 𝔄l)). rewrite syn_bsize_union.
      have := union_offset_bound UL 𝔄l i. lia.
    - by apply (IH x ζm q l).
    - (* a part seen as an array *)
      destruct Hin as [Hlen Hin].
      set y : ~~(arrayₛ ka Aa) := parray_set ka wa x.
      have Hy : syn_vbsize y = (ka * syn_bsize Aa)%nat by rewrite syn_vbsize_sized // syn_bsize_array.
      have Hx : syn_vbsize (𝔄:=sliceₛ Aa) x = (ka * syn_bsize Aa)%nat.
      { change (length x * syn_bsize Aa = ka * syn_bsize Aa)%nat. by rewrite Hlen. }
      have Hly : ptr_valid_range l (syn_vbsize y) by rewrite Hy -Hx.
      destruct (IH y ζm (fcode 0 ++ q) _ Hreg Hin Hsw Htp Hly) as (Hf & Hb & Hs').
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. fold y. rewrite -Hy Hs'.
      split; [split; [lia|done]|split; [|done]]. rewrite Hx -Hy. lia.
    - (* the focused element of a slice *)
      destruct Hin as (_ & Hk & Hin).
      set k := px_len px 0 in Hk Hin |- *. set y := nth k x w in Hin |- *.
      have Hvx : syn_vbsize (𝔄:=sliceₛ 𝔄s) x = (length x * syn_bsize 𝔄s)%nat by done.
      have Hle : k * syn_bsize 𝔄s + syn_bsize 𝔄s ≤ length x * syn_bsize 𝔄s.
      { rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. lia. }
      have Hly : ptr_valid_range (l +ₗ (k * syn_bsize 𝔄s)%nat) (syn_bsize 𝔄s).
      { eapply ptr_valid_range_shift; [exact Hl|]. rewrite Hvx. done. }
      have Hs0 : syn_sized 𝔄s by eapply ptr_valid_range_sized.
      have Ey : syn_vbsize y = syn_bsize 𝔄s by apply syn_vbsize_sized.
      have Hly' : ptr_valid_range (l +ₗ (k * syn_bsize 𝔄s)%nat) (syn_vbsize y) by rewrite Ey.
      destruct (IH y ζm (fcode k ++ q) _ Hreg Hin Hsw Htp Hly') as (Hf & Hb & Hs').
      rewrite Ey in Hs' Hb.
      cbn [pctx_hfits pctx_hole_offset pctx_hslot pctx_get]. fold k y. rewrite Hs'.
      split; [split; [lia|done]|split; [|done]].
      rewrite Hvx. lia.
  Qed.
End hfits_valid.

(** * The plug law of the bytes of byte trees: replacing the tree of a child by a tree of the
    same length overlays the bytes of the node at the offset of the child (the trees of the
    earlier fields of a struct, applied last by [fill_fields], disjoint from the child). *)

Lemma bt_fill_replace (offsets: list nat) (ta tb: list btree) t t' o base :
  offsets !! length ta = Some o → length (bt_bytes t') = length (bt_bytes t) →
  (∀ j o' t'', j < length ta → offsets !! j = Some o' → ta !! j = Some t'' →
    o' + length (bt_bytes t'') ≤ o ∨ o + length (bt_bytes t) ≤ o') →
  bt_bytes (bt_fill offsets (ta ++ t' :: tb) base) =
    list_inserts o (bt_bytes t') (bt_bytes (bt_fill offsets (ta ++ t :: tb) base)).
Proof.
  intros Ho Hl Hd. rewrite /bt_fill /= !fmap_app /=.
  apply fill_fields_replace_mid; [by rewrite length_fmap|done|].
  intros j o' m'' Hj Hz. rewrite lookup_zip_with in Hz.
  destruct (offsets !! j) as [o0|] eqn:Hoj; [|done]. simpl in Hz.
  rewrite list_lookup_fmap in Hz. destruct (ta !! j) as [t0|] eqn:Htj; [|done].
  simpl in Hz. injection Hz as <- <-. apply (Hd j); [by rewrite length_fmap in Hj|done|done].
Qed.

Lemma bt_mid_replace b1 b2 t t' :
  length (bt_bytes t') = length (bt_bytes t) →
  bt_bytes (bt_mid b1 t' b2) = list_inserts (length b1) (bt_bytes t') (bt_bytes (bt_mid b1 t b2)).
Proof.
  intros Hl. rewrite /bt_mid /=. apply list_eq=> j.
  destruct (decide (length b1 ≤ j < length b1 + length (bt_bytes t'))) as [Hj|Hj].
  - rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_r; [|lia]. rewrite lookup_app_l; [|lia]. done.
  - rewrite list_lookup_inserts_out; [|lia].
    destruct (decide (j < length b1)).
    + rewrite !lookup_app_l //.
    + rewrite !lookup_app_r; [|lia..]. by rewrite ?Hl.
Qed.

Lemma bt_app_replace_l t1 t1' t2 :
  length (bt_bytes t1') = length (bt_bytes t1) →
  bt_bytes (bt_app t1' t2) = list_inserts 0 (bt_bytes t1') (bt_bytes (bt_app t1 t2)).
Proof.
  intros Hl. rewrite /bt_app /=. apply list_eq=> j.
  destruct (decide (j < length (bt_bytes t1'))) as [Hj|Hj].
  - rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_l; [|lia]. by rewrite Nat.sub_0_r.
  - rewrite list_lookup_inserts_out; [|lia]. rewrite !lookup_app_r; [|lia..]. by rewrite Hl.
Qed.

Lemma bt_app_replace_r t1 t2 t2' :
  length (bt_bytes t2') = length (bt_bytes t2) →
  bt_bytes (bt_app t1 t2') = list_inserts (length (bt_bytes t1)) (bt_bytes t2') (bt_bytes (bt_app t1 t2)).
Proof.
  intros Hl. rewrite /bt_app /=. apply list_eq=> j.
  destruct (decide (length (bt_bytes t1) ≤ j < length (bt_bytes t1) + length (bt_bytes t2'))) as [Hj|Hj].
  - rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_r; [done|lia].
  - rewrite list_lookup_inserts_out; [|lia].
    destruct (decide (j < length (bt_bytes t1))).
    + rewrite !lookup_app_l //.
    + rewrite !lookup_ge_None_2 //; rewrite length_app; lia.
Qed.

(** The same for the marks ([bt_marks]: positional, as the bytes). *)
Lemma bt_fill_mreplace (offsets: list nat) (ta tb: list btree) t t' o base :
  offsets !! length ta = Some o → length (bt_bytes t') = length (bt_bytes t) →
  (∀ j o' t'', j < length ta → offsets !! j = Some o' → ta !! j = Some t'' →
    o' + length (bt_bytes t'') ≤ o ∨ o + length (bt_bytes t) ≤ o') →
  bt_marks (bt_fill offsets (ta ++ t' :: tb) base) =
    list_inserts o (bt_marks t') (bt_marks (bt_fill offsets (ta ++ t :: tb) base)).
Proof.
  intros Ho Hl Hd. rewrite !bt_marks_fill !fmap_app /=.
  apply fill_fields_replace_mid; [by rewrite length_fmap|by rewrite !length_bt_marks|].
  intros j o' m'' Hj Hz. rewrite lookup_zip_with in Hz.
  destruct (offsets !! j) as [o0|] eqn:Hoj; [|done]. simpl in Hz.
  rewrite list_lookup_fmap in Hz. destruct (ta !! j) as [t0|] eqn:Htj; [|done].
  simpl in Hz. injection Hz as <- <-. rewrite !length_bt_marks.
  apply (Hd j); [by rewrite length_fmap in Hj|done|done].
Qed.

Lemma bt_mid_mreplace b1 b2 t t' :
  length (bt_bytes t') = length (bt_bytes t) →
  bt_marks (bt_mid b1 t' b2) = list_inserts (length b1) (bt_marks t') (bt_marks (bt_mid b1 t b2)).
Proof.
  intros Hl. rewrite !bt_marks_mid.
  have E := list_inserts_mid (replicate (length b1) (@None fbyte)) (bt_marks t)
    (replicate (length b2) None) (bt_marks t') ltac:(by rewrite !length_bt_marks).
  rewrite length_replicate in E. by rewrite E.
Qed.

Lemma bt_app_mreplace_l t1 t1' t2 :
  length (bt_bytes t1') = length (bt_bytes t1) →
  bt_marks (bt_app t1' t2) = list_inserts 0 (bt_marks t1') (bt_marks (bt_app t1 t2)).
Proof.
  intros Hl. rewrite !bt_marks_app. apply list_eq=> j.
  have Hl' : length (bt_marks t1') = length (bt_marks t1) by rewrite !length_bt_marks.
  destruct (decide (j < length (bt_marks t1'))) as [Hj|Hj].
  - rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_l; [|lia]. by rewrite Nat.sub_0_r.
  - rewrite list_lookup_inserts_out; [|lia]. rewrite !lookup_app_r; [|lia..]. by rewrite Hl'.
Qed.

Lemma bt_app_mreplace_r t1 t2 t2' :
  length (bt_bytes t2') = length (bt_bytes t2) →
  bt_marks (bt_app t1 t2') = list_inserts (length (bt_bytes t1)) (bt_marks t2') (bt_marks (bt_app t1 t2)).
Proof.
  intros Hl. rewrite !bt_marks_app -(length_bt_marks t1). apply list_eq=> j.
  have Hl' : length (bt_marks t2') = length (bt_marks t2) by rewrite !length_bt_marks.
  destruct (decide (length (bt_marks t1) ≤ j < length (bt_marks t1) + length (bt_marks t2'))) as [Hj|Hj].
  - rewrite list_lookup_inserts; [|lia|rewrite !length_app; lia].
    rewrite lookup_app_r; [done|lia].
  - rewrite list_lookup_inserts_out; [|lia].
    destruct (decide (j < length (bt_marks t1))).
    + rewrite !lookup_app_l //.
    + rewrite !lookup_ge_None_2 //; rewrite length_app; lia.
Qed.

