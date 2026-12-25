From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map.
From lrust.typing Require Export type gcont.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From guarding Require Import guard tactics.
From iris.program_logic Require Import ectx_lifting.
From lrust.lang Require tactics.
Set Default Proof Using "Type".

(** * Cells as guarded mutable borrows: the decodability layer

(See [design_docs/guarded-mutable-borrows-plan.md].) The bytes of the types are these
contents ([bytes_own] in [typing/own.v]), and
the [PCell] types are defined on them ([typing/pcell.v]). A cell is an instance [γ] of the GMB library ([lifetime/guarded_bor.v]) over ordinary
memory: the placement is the location [l] of the cell, the logical contents are a fancy
value [fv], and the contents are

  [gcont l m fv := ∃ R fbs, gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv]

(the _exact fancy bytes_ of [fv] at [l], at the MiniRust type [m] of the cell):
- [gfbytes l fbs] owns the plain bytes of [fbs] at their locations ([inr b] at [l +ₗ i]);
  the positions of nested cells ([inl _]) are not owned there;
- [gcells l m fv] owns the move right [gmb_a γ' (l +ₗ o)] of every cell [FVCell g'] nested
  in [fv] (at its offset [o], following the structure of [m]), with the registry fact
  [gcell_reg g' γ' (mty_erase m')] that names its instance and the erased type of its
  sub-type [m'].

So decodability (the bytes of a cell decode at its MiniRust type) is a
property of the contents, held by whoever has them: the instance when idle, the mover during
a move (L1), the borrow during a lend (L3). [gcont] also is the predicate of a value with cells at [l]
that is not itself the contents of a cell (a typed move moves such values).

A cell id [g] (the fancy value [FVCell g]) is registered in a global _registry_ (a ghost map
[g ↦ (γ, m)] with persistent fragments, [m] the type of the contents with its pointer types
erased, [mty_erase]), kept in the invariant [gcells_ctx] together with
the instance invariants [gmb_inv (gcont_c m) γ] of all cells. A typed move of a value with
cells opens the registry once (one credit for its later): it moves all the cells of the
value, and the cells nested in them, recursively ([gcont_open]), so that the location holds
plain bytes that decode at [m]; the cells travel with the moved value as closers
([gtransit]), which put them back at the new location ([gtransit_close]): the new bytes may
be any bytes that decode to the same value (re-encoding, as in Rust). The recursion is
well-founded because the instances of a chain of nested cells are distinct (each is in the
moving state, [gmb_moving], while its descendants are moved) and registered, and the
registry is finite. *)

(** The definitions of the registry, of the contents [gcont] and of the masks are in
    [typing/gcont.v]. *)

(** ** Lists and big separating conjunctions over fields *)

(** The position [i] is in the range of [n] positions at [o]. *)
Definition in_rng (o n i : nat) : Prop := (o ≤ i < o + n)%nat.

Lemma in_field_cons f fs i : in_field (f :: fs) i ↔ in_rng f.1 (mty_size f.2) i ∨ in_field fs i.
Proof.
  rewrite /in_field /in_rng. split.
  - intros (f' & [->|Hf']%elem_of_cons & Hi); [by left|]. right. by exists f'.
  - intros [Hi|(f' & Hf' & Hi)]; [exists f; split; [by left|done]|].
    exists f'. split; [by right|done].
Qed.

Section big_fields.
  Context {PROP : bi}.

  Lemma big_sepL_select {A} (P : nat → Prop) `{!∀ i, Decision (P i)}
      (Φ : nat → A → PROP) (xs : list A) :
    ([∗ list] i ↦ x ∈ xs, Φ i x) ⊣⊢
    ([∗ list] i ↦ x ∈ xs, if decide (P i) then Φ i x else emp) ∗
    ([∗ list] i ↦ x ∈ xs, if decide (P i) then emp else Φ i x).
  Proof.
    rewrite -big_sepL_sep. apply big_sepL_proper=> i x _.
    case_decide; by rewrite ?left_id ?right_id.
  Qed.

  Lemma big_sepL_rng {A} (Φ : nat → A → PROP) (xs : list A) o n :
    (o + n ≤ length xs)%nat →
    ([∗ list] i ↦ x ∈ xs, if decide (in_rng o n i) then Φ i x else emp) ⊣⊢
    ([∗ list] j ↦ x ∈ list_slice o n xs, Φ (o + j)%nat x).
  Proof.
    intros Hlen.
    rewrite -{1}(take_drop o xs) -{1}(take_drop n (drop o xs)) big_sepL_app big_sepL_app.
    have Ho : length (take o xs) = o by rewrite length_take; lia.
    have Hn : length (take n (drop o xs)) = n by rewrite length_take length_drop; lia.
    rewrite Ho Hn. rewrite (big_sepL_proper _ (λ _ _, emp%I) (take o xs)); last first.
    { intros i x Hi. apply lookup_lt_Some in Hi. case_decide as Hc; [|done].
      exfalso. move: Hc. rewrite /in_rng. lia. }
    rewrite (big_sepL_proper _ (λ _ _, emp%I) (drop n (drop o xs))); last first.
    { intros i x _. case_decide as Hc; [|done]. exfalso. move: Hc. rewrite /in_rng. lia. }
    rewrite !big_sepL_emp left_id right_id /list_slice.
    apply big_sepL_proper=> j x Hj. apply lookup_lt_Some in Hj. rewrite Hn in Hj.
    case_decide as Hc; [done|]. exfalso. apply Hc. rewrite /in_rng. lia.
  Qed.

  (** A list splits along disjoint fields into the slices of the fields and the rest. *)
  Lemma big_sepL_fields {A} (Φ : nat → A → PROP) (xs : list A) (fs : list (nat * mty)) :
    fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length xs)%nat fs →
    ([∗ list] i ↦ x ∈ xs, Φ i x) ⊣⊢
    ([∗ list] f ∈ fs, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2) xs, Φ (f.1 + j)%nat x) ∗
    ([∗ list] i ↦ x ∈ xs, if decide (in_field fs i) then emp else Φ i x).
  Proof.
    revert Φ. induction fs as [|f fs IH]; intros Φ Hdisj Hin.
    - rewrite big_sepL_nil left_id. apply big_sepL_proper=> i x _.
      case_decide as Hc; [|done]. by destruct Hc as (f & ?%elem_of_nil & _).
    - apply fields_disjoint_cons in Hdisj as [Hf Hdisj]. inversion Hin as [|? ? Hinf Hins]; subst.
      rewrite (big_sepL_select (in_rng f.1 (mty_size f.2))) big_sepL_rng //.
      rewrite (IH _ Hdisj Hins) big_sepL_cons -assoc. f_equiv. f_equiv.
      + apply big_sepL_proper=> k f' Hk. apply big_sepL_proper=> j x Hj.
        apply lookup_lt_Some in Hj. rewrite /list_slice length_take in Hj.
        have := Forall_lookup_1 _ _ _ _ Hf Hk. simpl. intros Hd.
        case_decide as Hc; [|done]. exfalso. move: Hc. rewrite /in_rng. lia.
      + apply big_sepL_proper=> i x _. pose proof (in_field_cons f fs i) as Hiff.
        destruct (decide (in_field (f :: fs) i)), (decide (in_rng f.1 (mty_size f.2) i)),
          (decide (in_field fs i)); try done; exfalso; naive_solver.
  Qed.

  Lemma big_sepL_same_length {A B} (Φ : nat → A → PROP) (Ψ : nat → B → PROP) xs ys :
    length xs = length ys →
    (∀ i x y, xs !! i = Some x → ys !! i = Some y → Φ i x ⊣⊢ Ψ i y) →
    ([∗ list] i ↦ x ∈ xs, Φ i x) ⊣⊢ ([∗ list] i ↦ y ∈ ys, Ψ i y).
  Proof.
    revert Φ Ψ ys. induction xs as [|x xs IH]; intros Φ Ψ [|y ys] Hlen HΦ; simpl in *; try lia; [done|].
    rewrite (HΦ 0%nat x y) //. f_equiv. apply IH; [lia|]. intros i ???. by apply (HΦ (S i)).
  Qed.

End big_fields.

Section big_fupd.
  Context `{!invGS Σ}.

  Lemma big_sepL_exist_list {A B} (Φ : nat → A → B → iProp Σ) (xs : list A) :
    ([∗ list] i ↦ x ∈ xs, ∃ y, Φ i x y) ⊢
    ∃ ys, ⌜length ys = length xs⌝ ∗ [∗ list] i ↦ x;y ∈ xs;ys, Φ i x y.
  Proof.
    revert Φ. induction xs as [|x xs IH]; intros Φ.
    - iIntros "_". iExists []. by iSplit.
    - rewrite big_sepL_cons. iIntros "[[%y H] Hs]". iDestruct (IH (λ i, Φ (S i)) with "Hs") as "(%ys & %Hl & Hs)".
      iExists (y :: ys). rewrite big_sepL2_cons. iFrame. iPureIntro. simpl. lia.
  Qed.

  (** Running a family of updates over a list, threading a state [S]. *)
  Lemma big_sepL_fupd_thread {A} E (St : iProp Σ) (IN OUT : nat → A → iProp Σ) (xs : list A) :
    (∀ k x, xs !! k = Some x → St ∗ IN k x ⊢ |={E}=> St ∗ OUT k x) →
    St ∗ ([∗ list] k ↦ x ∈ xs, IN k x) ⊢ |={E}=> St ∗ [∗ list] k ↦ x ∈ xs, OUT k x.
  Proof.
    revert IN OUT. induction xs as [|x xs IH]; intros IN OUT Hstep.
    - iIntros "[$ _]". by iModIntro.
    - rewrite !big_sepL_cons. iIntros "[S [I Is]]".
      iMod (Hstep 0%nat x with "[$S $I]") as "[S $]"; [done|].
      iApply (IH (λ k, IN (S k)) (λ k, OUT (S k)) with "[$S $Is]").
      intros k y Hk. by apply (Hstep (S k)).
  Qed.
End big_fupd.

(** Fancy bytes with new plain bytes, on slices. *)
Lemma fb_mix_slice fbs bs o n : list_slice o n (fb_mix fbs bs) = fb_mix (list_slice o n fbs) (list_slice o n bs).
Proof. by rewrite /fb_mix /list_slice -zip_with_take -zip_with_drop. Qed.


(** ** Moving all the cells of a value: the deep opening *)
Section gcells_open.
  Context `{!typeG Σ}.
  Implicit Types (l : thin_ptr) (m : mty) (fv : FValue) (fbs : list (positive + abyte)).
  Notation gca γ l := (gmb_a (S:=thin_ptr) (T:=FValue) γ l).

  Lemma big_sepL2_to_sepL_l {A B} (Φ : nat → A → B → iProp Σ) (Ψ : nat → A → iProp Σ)
      (xs : list A) (ys : list B) :
    (∀ k x y, xs !! k = Some x → ys !! k = Some y → Φ k x y ⊢ Ψ k x) →
    ([∗ list] k ↦ x;y ∈ xs;ys, Φ k x y) ⊢ [∗ list] k ↦ x ∈ xs, Ψ k x.
  Proof.
    iIntros (HΦ) "H". iDestruct (big_sepL2_impl _ (λ k x y, Ψ k x) with "H []") as "H".
    { iIntros "!>" (k x y Hx Hy) "H". by iApply HΦ. }
    rewrite big_sepL2_const_sepL_l. by iDestruct "H" as "[_ $]".
  Qed.

  Lemma big_sepL_zip_fst {A B} (Φ : nat → A → iProp Σ) (xs : list A) (ys : list B) :
    length xs ≤ length ys →
    ([∗ list] k ↦ p ∈ zip xs ys, Φ k p.1) ⊣⊢ [∗ list] k ↦ x ∈ xs, Φ k x.
  Proof. intros. by rewrite -(big_sepL_fmap fst) fst_zip. Qed.

  Lemma big_sepL_zip_snd {A B} (Φ : nat → B → iProp Σ) (xs : list A) (ys : list B) :
    length ys ≤ length xs →
    ([∗ list] k ↦ p ∈ zip xs ys, Φ k p.2) ⊣⊢ [∗ list] k ↦ y ∈ ys, Φ k y.
  Proof. intros. by rewrite -(big_sepL_fmap snd) snd_zip. Qed.

  Lemma gcells_tuple_zip l fs sz al fvs :
    length fvs = length fs →
    gcells l (MTuple fs sz al) (FVTuple fvs) ⊣⊢
    [∗ list] k ↦ p ∈ zip fs fvs, gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2.
  Proof.
    intros Hlen. rewrite gcells_tuple. apply big_sepL_same_length.
    { rewrite length_zip_with. lia. }
    intros k fv p Hfv Hp. apply lookup_zip_with_Some in Hp as ([o fm] & fv' & -> & Hf & Hfv').
    rewrite Hfv in Hfv'. injection Hfv' as <-. by rewrite Hf.
  Qed.

  (** The tokens of the cells that are being moved (the ancestors of the current one). *)
  Definition gtoks (A : list (gmb_name * FValue)) : iProp Σ :=
    [∗ list] a ∈ A, gmb_moving (S:=thin_ptr) a.1 a.2.

  Lemma gtoks_excl A γ l : gtoks A -∗ gca γ l -∗ ⌜γ ∉ A.*1⌝.
  Proof.
    iIntros "Toks Ha %Hin". apply elem_of_list_fmap in Hin as ([γ' t] & -> & Hin).
    iDestruct (big_sepL_elem_of with "Toks") as "T"; [done|].
    iApply (gmb_a_moving_excl with "Ha T").
  Qed.

  (** The registered instance invariants. *)
  Definition greg_ctx (Reg : gmap positive (gmb_name * mty)) : iProp Σ :=
    [∗ map] g ↦ e ∈ Reg, gmb_inv (gcont_c e.2) e.1 ∗ ⌜gmb_bmask e.1 = lazyB⌝.
  Global Instance greg_ctx_persistent Reg : Persistent (greg_ctx Reg).
  Proof. apply _. Qed.

  Lemma reg_count (Reg : gmap positive (gmb_name * mty)) (A : list (gmb_name * FValue)) :
    NoDup A.*1 → (∀ a, a ∈ A → ∃ g m', Reg !! g = Some (a.1, m')) → length A ≤ size Reg.
  Proof.
    intros Hnd Hin. rewrite -length_map_to_list -(length_fmap fst A)
      -(length_fmap (λ e : positive * (gmb_name * mty), e.2.1) (map_to_list Reg)).
    apply submseteq_length, NoDup_submseteq; [done|].
    intros γ (a & -> & Ha)%elem_of_list_fmap. destruct (Hin a Ha) as (g & m' & Hg).
    apply elem_of_list_fmap. exists (g, (a.1, m')). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  (** The closer of a deep opening: bytes at [l'] that decode to the same value give the
      fancy bytes of [fv] at [l'] (with the plain bytes of [bs']), the cells at their new
      locations, and the representation. *)
  Definition gclose R m fbs fv (v : Value) : iProp Σ :=
    ∀ l' bs', ⌜decode_value m bs' = Some v⌝ -∗ l' ↦b bs' ={lazyE}=∗
      gfbytes l' (fb_mix fbs bs') ∗ gcells l' m fv ∗ ⌜frepr R m (fb_mix fbs bs') fv⌝.

  (** The opened bytes [bs] keep the plain bytes of [fbs] (so that the chunks of a union
      are kept by a typed move). *)
  Definition fb_agree fbs (bs : list abyte) : Prop :=
    ∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b.

  (** The statement of the deep opening, with fuel [k] for the depth of the nesting of
      cells. [A] are the cells being moved around the current value (with their tokens),
      [Reg] is the registry. *)
  Definition gopen_stmt Reg (k : nat) R m fbs fv : Prop :=
    ∀ (A : list (gmb_name * FValue)) l, mty_wf m → NoDup A.*1 →
      (∀ a, a ∈ A → ∃ g m', Reg !! g = Some (a.1, m')) → (size Reg ≤ length A + k)%nat →
      ⊢ greg_ctx Reg -∗ ghost_map_auth gcells_name 1 Reg -∗ gtoks A -∗ gfbytes l fbs -∗
        gcells l m fv ={lazyE}=∗ ∃ bs v, ghost_map_auth gcells_name 1 Reg ∗ gtoks A ∗
          l ↦b bs ∗ ⌜decode_value m bs = Some v⌝ ∗ ⌜fb_agree fbs bs⌝ ∗ gclose R m fbs fv v.

  (** The deep opening of the fields of a tuple (or of the payload of an enum). *)
  Lemma gopen_fields Reg k R fs (fvs : list FValue) fbs A l :
    fields_disjoint fs → Forall (λ f, f.1 + mty_size f.2 ≤ length fbs)%nat fs →
    Forall (λ f, mty_wf f.2) fs → length fvs = length fs →
    (∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb) →
    (∀ j f fvj, fs !! j = Some f → fvs !! j = Some fvj →
       gopen_stmt Reg k R f.2 (list_slice f.1 (mty_size f.2) fbs) fvj) →
    NoDup A.*1 → (∀ a, a ∈ A → ∃ g m', Reg !! g = Some (a.1, m')) →
    (size Reg ≤ length A + k)%nat →
    greg_ctx Reg -∗ ghost_map_auth gcells_name 1 Reg -∗ gtoks A -∗ gfbytes l fbs -∗
    ([∗ list] j ↦ p ∈ zip fs fvs, gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2) ={lazyE}=∗
    ∃ bs vs, ghost_map_auth gcells_name 1 Reg ∗ gtoks A ∗ l ↦b bs ∗
      ⌜length bs = length fbs ∧ length vs = length fs ∧
       (∀ j f vj, fs !! j = Some f → vs !! j = Some vj →
          decode_value f.2 (list_slice f.1 (mty_size f.2) bs) = Some vj) ∧
       (∀ i, ¬ in_field fs i → bs !! i = (fb_erase <$> fbs) !! i) ∧ fb_agree fbs bs⌝ ∗
      (∀ l' bs', ⌜length bs' = length fbs⌝ -∗
         ⌜∀ j f vj, fs !! j = Some f → vs !! j = Some vj →
            decode_value f.2 (list_slice f.1 (mty_size f.2) bs') = Some vj⌝ -∗
         l' ↦b bs' ={lazyE}=∗
         gfbytes l' (fb_mix fbs bs') ∗ ([∗ list] j ↦ p ∈ zip fs fvs, gcells (l' +ₗ Z.of_nat p.1.1) p.1.2 p.2) ∗
         ⌜∀ j f fvj, fs !! j = Some f → fvs !! j = Some fvj →
            frepr R f.2 (list_slice f.1 (mty_size f.2) (fb_mix fbs bs')) fvj⌝).
  Proof.
    iIntros (Hdisj Hin Hwf Hlenf Hpad IH HA Hrng Hsz) "#Ctx Auth Toks Hfb Hc".
    have Hlz : length (zip fs fvs) = length fs by rewrite length_zip_with; lia.
    have Hzip : ∀ j p, zip fs fvs !! j = Some p → fs !! j = Some p.1 ∧ fvs !! j = Some p.2.
    { intros j p (f & fvj & -> & ? & ?)%lookup_zip_with_Some. done. }
    rewrite /gfbytes (big_sepL_fields _ fbs fs) //. iDestruct "Hfb" as "[Hfbf Hpad]".
    iAssert ([∗ list] j ↦ p ∈ zip fs fvs,
      gfbytes (l +ₗ Z.of_nat p.1.1) (list_slice p.1.1 (mty_size p.1.2) fbs) ∗ gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2)%I
      with "[Hfbf Hc]" as "Hin".
    { rewrite big_sepL_sep. iFrame "Hc".
      rewrite (big_sepL_zip_fst (λ _ f, gfbytes (l +ₗ Z.of_nat f.1) (list_slice f.1 (mty_size f.2) fbs))); [|lia].
      iApply (big_sepL_impl with "Hfbf"). iIntros "!>" (j f _) "H". by rewrite gfbytes_shift. }
    iMod (big_sepL_fupd_thread lazyE (greg_ctx Reg ∗ ghost_map_auth gcells_name 1 Reg ∗ gtoks A)
      _ (λ j p, ∃ y : list abyte * Value, (l +ₗ Z.of_nat p.1.1) ↦b y.1 ∗
         ⌜decode_value p.1.2 y.1 = Some y.2⌝ ∗
         ⌜fb_agree (list_slice p.1.1 (mty_size p.1.2) fbs) y.1⌝ ∗
         gclose R p.1.2 (list_slice p.1.1 (mty_size p.1.2) fbs) p.2 y.2)%I
      with "[$Ctx $Auth $Toks $Hin]") as "[(_ & Auth & Toks) Hout]".
    { intros j p Hp. destruct (Hzip j p Hp) as [Hf Hfv].
      iIntros "[(#Ctx' & Auth & Toks) [Hfb Hc]]".
      iMod (IH j p.1 p.2 Hf Hfv A (l +ₗ Z.of_nat p.1.1) with "Ctx' Auth Toks Hfb Hc")
        as (bs v) "(Auth & Toks & Hbs & %Hd & %Hag & Cl)"; [|done..|].
      { exact (Forall_lookup_1 _ _ _ _ Hwf Hf). }
      iModIntro. iFrame "Ctx' Auth Toks". iExists (bs, v). by iFrame. }
    iDestruct (big_sepL_exist_list with "Hout") as (ys) "[%Hlys Hout]".
    rewrite Hlz in Hlys.
    iDestruct (big_sepL2_sep with "Hout") as "[Hbs Hout]".
    iDestruct (big_sepL2_sep with "Hout") as "[Hdec Hcl]".
    iDestruct (big_sepL2_sep with "Hcl") as "[Hagr Hcl]".
    iDestruct (big_sepL2_pure_1 with "Hdec") as %Hdec.
    iDestruct (big_sepL2_pure_1 with "Hagr") as %Hagr.
    set ins := zip_with (λ (p : (nat * mty) * FValue) (y : list abyte * Value), (p.1.1, y.1)) (zip fs fvs) ys.
    set bs := fill_fields ins ((fb_erase <$> fbs)).
    have Hlenbs : length bs = length fbs by rewrite length_fill_fields length_fmap.
    have Hins : ∀ j p y, zip fs fvs !! j = Some p → ys !! j = Some y → ins !! j = Some (p.1.1, y.1).
    { intros j p y Hp Hy. by rewrite /ins lookup_zip_with Hp /= Hy. }
    have Hslice : ∀ j p y, zip fs fvs !! j = Some p → ys !! j = Some y →
      list_slice p.1.1 (mty_size p.1.2) bs = y.1.
    { intros j p y Hp Hy. have Hly := decode_value_length _ _ _ (Hdec j p y Hp Hy).
      rewrite -Hly. apply (list_slice_fill_fields ins _ j); [by apply Hins| |].
      - intros j' o' e' Hj' (p' & y' & [= -> ->] & Hp' & Hy')%lookup_zip_with_Some.
        destruct (Hzip _ _ Hp) as [Hf _]. destruct (Hzip _ _ Hp') as [Hf' _].
        rewrite (decode_value_length _ _ _ (Hdec j' p' y' Hp' Hy')) Hly.
        destruct p as [[o fm] fvj], p' as [[o2 fm2] fvj']; simpl in *.
        destruct (Hdisj j' j o2 fm2 o fm) as [?|?]; [done|done|done|lia|lia].
      - rewrite Hly length_fmap. destruct (Hzip _ _ Hp) as [Hf _].
        exact (Forall_lookup_1 _ _ _ _ Hin Hf). }
    have Hpadbs : ∀ i, ¬ in_field fs i → bs !! i = (fb_erase <$> fbs) !! i.
    { intros i Hi. apply lookup_fill_fields_out.
      intros j o e (p & y & [= -> ->] & Hp & Hy)%lookup_zip_with_Some.
      destruct (Hzip _ _ Hp) as [Hf _].
      rewrite (decode_value_length _ _ _ (Hdec j p y Hp Hy)).
      destruct (decide (p.1.1 ≤ i < p.1.1 + mty_size p.1.2)%nat); [|lia].
      exfalso. apply Hi. exists p.1. split; [by eapply elem_of_list_lookup_2|done]. }
    have Hagbs : fb_agree fbs bs.
    { intros i b Hi. destruct (decide (in_field fs i)) as [(f & Hf & Hfi)|Hnf].
      - apply elem_of_list_lookup in Hf as [j Hf].
        destruct (lookup_lt_is_Some_2 fvs j) as [fvj Hfvj]; [rewrite Hlenf; by eapply lookup_lt_Some|].
        have Hp : zip fs fvs !! j = Some (f, fvj) by rewrite lookup_zip_with Hf /= Hfvj.
        destruct (lookup_lt_is_Some_2 ys j) as [y Hy]; [rewrite Hlys; by eapply lookup_lt_Some|].
        have Hs := Hslice j _ y Hp Hy. have Ha := Hagr j _ y Hp Hy. simpl in Hs, Ha.
        have := Ha (i - f.1)%nat b. rewrite lookup_list_slice decide_True; [|lia].
        rewrite (_ : (f.1 + (i - f.1) = i)%nat); [|lia]. intros Hyb. specialize (Hyb Hi).
        rewrite -Hs lookup_list_slice decide_True in Hyb; [|lia].
        by rewrite (_ : (f.1 + (i - f.1) = i)%nat) in Hyb; [|lia].
      - by rewrite Hpadbs // list_lookup_fmap Hi. }
    iModIntro. iExists bs, ys.*2. iFrame "Auth Toks". iSplitL "Hbs Hpad"; [|iSplit].
    - rewrite heap_mapsto_bytes_pos (big_sepL_fields _ bs fs) //; last by rewrite Hlenbs.
      iSplitL "Hbs".
      + rewrite -(big_sepL_zip_fst (λ _ f, [∗ list] j ↦ b ∈ list_slice f.1 (mty_size f.2) bs,
          (l +ₗ (f.1 + j)%nat) ↦b [b])%I fs fvs); [|lia].
        iApply (big_sepL2_to_sepL_l with "Hbs"). intros j p y Hp Hy. rewrite (Hslice j p y Hp Hy).
        by rewrite heap_mapsto_bytes_pos_shift.
      + iApply (big_sepL_same_length with "Hpad"); [done|]. intros i b fb Hb Hfb.
        case_decide as Hi; [done|]. destruct (Hpad i fb Hfb Hi) as [b' ->].
        rewrite Hpadbs // list_lookup_fmap Hfb /= in Hb. by injection Hb as ->.
    - iPureIntro. split_and!; [done|by rewrite length_fmap|..|done|done].
      intros j f vj Hf Hvj. rewrite list_lookup_fmap in Hvj.
      destruct (ys !! j) as [y|] eqn:Hy; [|done]. injection Hvj as <-.
      destruct (fvs !! j) as [fvj|] eqn:Hfvj; [|apply lookup_ge_None in Hfvj; apply lookup_lt_Some in Hf; lia].
      have Hp : zip fs fvs !! j = Some (f, fvj) by rewrite lookup_zip_with Hf /= Hfvj.
      by rewrite (Hslice j _ y Hp Hy) (Hdec j _ y Hp Hy).
    - iIntros (l' bs' Hlen' Hdec') "Hbs'".
      rewrite heap_mapsto_bytes_pos (big_sepL_fields _ bs' fs) //; last by rewrite Hlen'.
      iDestruct "Hbs'" as "[Hf' Hp']".
      iAssert ([∗ list] j ↦ p;y ∈ zip fs fvs;ys,
        (l' +ₗ Z.of_nat p.1.1) ↦b list_slice p.1.1 (mty_size p.1.2) bs')%I with "[Hf']" as "Hf'".
      { rewrite big_sepL2_const_sepL_l. iSplit; [iPureIntro; lia|].
        rewrite (big_sepL_zip_fst (λ _ f, (l' +ₗ Z.of_nat f.1) ↦b list_slice f.1 (mty_size f.2) bs')%I); [|lia].
        iApply (big_sepL_impl with "Hf'"). iIntros "!>" (j f _) "H".
        by rewrite heap_mapsto_bytes_pos_shift. }
      iCombine "Hf' Hcl" as "H". rewrite -big_sepL2_sep.
      iMod (big_sepL2_fupd _ (λ j p y, gfbytes (l' +ₗ Z.of_nat p.1.1)
          (fb_mix (list_slice p.1.1 (mty_size p.1.2) fbs) (list_slice p.1.1 (mty_size p.1.2) bs')) ∗
          gcells (l' +ₗ Z.of_nat p.1.1) p.1.2 p.2 ∗
          ⌜frepr R p.1.2 (fb_mix (list_slice p.1.1 (mty_size p.1.2) fbs)
             (list_slice p.1.1 (mty_size p.1.2) bs')) p.2⌝)%I with "[H]") as "H".
      { iApply (big_sepL2_impl with "H"). iIntros "!>" (j p y Hp Hy) "[Hb Cl]".
        destruct (Hzip _ _ Hp) as [Hf _].
        iApply ("Cl" with "[] Hb"). iPureIntro. apply (Hdec' j p.1); [done|].
        by rewrite list_lookup_fmap Hy. }
      iDestruct (big_sepL2_sep with "H") as "[Hfb H]".
      iDestruct (big_sepL2_sep with "H") as "[Hc Hrep]".
      iDestruct (big_sepL2_pure_1 with "Hrep") as %Hrep.
      iModIntro. iSplitL "Hfb Hp'"; [|iSplitL "Hc"].
      + rewrite /gfbytes (big_sepL_fields _ (fb_mix fbs bs') fs) //; last first.
        { rewrite fb_mix_length //. }
        iSplitL "Hfb".
        * rewrite -(big_sepL_zip_fst (λ _ f, [∗ list] j ↦ x ∈ list_slice f.1 (mty_size f.2)
            (fb_mix fbs bs'), gfb (l' +ₗ (f.1 + j)%nat) x)%I fs fvs); [|lia].
          iApply (big_sepL2_to_sepL_l with "Hfb"). intros j p y Hp Hy.
          rewrite fb_mix_slice. apply big_sepL_mono=> ???. by rewrite shift_thin_ptr_assoc_nat.
        * iApply (big_sepL_same_length with "Hp'"); [by rewrite fb_mix_length|].
          intros i fb b Hfb Hb. case_decide as Hi; [done|].
          destruct (lookup_lt_is_Some_2 fbs i) as [fb0 Hfb0].
          { rewrite -Hlen'. by eapply lookup_lt_Some. }
          destruct (Hpad i fb0 Hfb0 Hi) as [b0 ->].
          rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb) in Hfb. by injection Hfb as <-.
      + iApply (big_sepL2_to_sepL_l with "Hc"). by intros.
      + iPureIntro. intros j f fvj Hf Hfvj.
        have Hp : zip fs fvs !! j = Some (f, fvj) by rewrite lookup_zip_with Hf /= Hfvj.
        destruct (lookup_lt_is_Some_2 ys j) as [y Hy]; [rewrite Hlys; by eapply lookup_lt_Some|].
        rewrite fb_mix_slice. exact (Hrep j _ y Hp Hy).
  Qed.
  Lemma gtoks_cons a A : gtoks (a :: A) ⊣⊢ gmb_moving (S:=thin_ptr) a.1 a.2 ∗ gtoks A.
  Proof. by rewrite /gtoks big_sepL_cons. Qed.

  Lemma fb_mix_take n fbs bs : take n (fb_mix fbs bs) = fb_mix (take n fbs) (take n bs).
  Proof. by rewrite /fb_mix -zip_with_take. Qed.


  (** The deep opening: by induction on the fuel, and on the representation. *)
  Lemma gopen_rec Reg k R m fbs fv : reg_wf R → frepr R m fbs fv → gopen_stmt Reg k R m fbs fv.
  Proof.
    revert R m fbs fv. induction k as [k IHk] using lt_wf_ind. intros R m fbs fv HR Hrep.
    induction Hrep as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars dc sz al fbs t vm o tg d Hlen Hdc Ht0 Hvm Hd IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad];
      intros A l Hwf HA Hrng Hsz; iIntros "#Ctx Auth Toks Hfb Hc".
    - (* a cell: move it, and open its contents with less fuel; a zero-sized cell is not
         opened (no bytes; its contents stay in the instance) *)
      iEval (simpl) in "Hc". iDestruct "Hc" as (γ) "[#Hreg Ha]".
      destruct (decide (mty_size m = 0)) as [Hz|Hnz].
      { iDestruct (gcell_reg_zst with "Hreg") as %[v Hdv]; [by rewrite mty_size_erase|].
        rewrite decode_value_erase in Hdv.
        have Hcs := reg_wf_length _ _ _ _ HR Hg. rewrite mty_size_erase Hz in Hcs. destruct cs; [|done].
        iModIntro. iExists [], v. iFrame "Auth Toks". iSplitR; [by rewrite heap_mapsto_bytes_nil|].
        iSplit; [done|]. iSplit.
        { iPureIntro. intros i b Hi. by rewrite lookup_nil in Hi. }
        iIntros (l' bs' Hd') "Hbs'". have Hl' := decode_value_length _ _ _ Hd'. rewrite Hz in Hl'.
        destruct bs'; [|done]. iModIntro. iSplitR; [by rewrite /gfbytes|]. iSplitL.
        - iEval (simpl). iExists γ. iFrame "Hreg". by iApply gcell_mr_zst_intro.
        - iPureIntro. exact (frepr_cell R m g [] Hg). }
      rewrite gcell_mr_nz //.
      iDestruct (ghost_map_lookup with "Auth [Hreg]") as %Hγ; [by iApply gcell_reg_elem|].
      iDestruct (big_sepM_lookup with "Ctx") as "[#GI %Hbm]"; [exact Hγ|]. simpl in Hbm.
      iDestruct (gtoks_excl with "Toks Ha") as %Hnin.
      iMod (gmb_move_tok (gcont_c (mty_erase m)) lazyE γ l with "GI Ha") as (t) "(Hct & Tok & Back)".
      { rewrite Hbm. pose proof lazyB_lazyE. rewrite /lazyE. set_solver. }
      have HA' : NoDup ((γ, t) :: A).*1 by constructor.
      have Hrng' : ∀ a, a ∈ (γ, t) :: A → ∃ g m', Reg !! g = Some (a.1, m').
      { intros a [->|Ha]%elem_of_cons; [by exists g, (mty_erase m)|by apply Hrng]. }
      have Hcount := reg_count _ _ HA' Hrng'. simpl in Hcount.
      destruct k as [|k']; [lia|].
      iDestruct "Hct" as (fbs' R') "(Hfb' & [%Hrep' %HR'] & Hc')".
      rewrite frepr_erase in Hrep'. iEval (rewrite gcells_erase) in "Hc'".
      iMod (IHk k' ltac:(lia) R' m fbs' t HR' Hrep' ((γ, t) :: A) l Hwf HA' Hrng' ltac:(simpl; lia)
        with "Ctx Auth [Tok Toks] Hfb' Hc'") as (bs v) "(Auth & Toks' & Hbs & %Hd & _ & Cl)".
      { rewrite gtoks_cons. iFrame. }
      rewrite gtoks_cons. iDestruct "Toks'" as "[Tok Toks]".
      iModIntro. iExists bs, v. iFrame "Auth Toks Hbs". iSplit; [done|]. iSplit.
      { iPureIntro. intros i b Hi. apply list_lookup_fmap_Some in Hi as (? & _ & ?). done. }
      iIntros (l' bs' Hd') "Hbs'". have Hlen := decode_value_length _ _ _ Hd'.
      iDestruct (heap_mapsto_bytes_in_alloc with "Hbs'") as "[Hbs' #Hw]"; [intros ->; simpl in *; lia|].
      iMod ("Cl" with "[//] Hbs'") as "(Hfb' & Hc' & %Hrep'')".
      iMod ("Back" $! l' with "Tok [Hfb' Hc']") as "Ha'".
      { rewrite /gmb_c. iExists _. rewrite gcont_c_erase. iExists R'. by iFrame. }
      iModIntro. have Hcs := reg_wf_length _ _ _ _ HR Hg. rewrite mty_size_erase in Hcs.
      rewrite fb_mix_cells; [|lia]. iSplitR.
      { rewrite gfbytes_cells; [iExact "Hw"|]. intros ->. simpl in *. lia. }
      iSplitL.
      + iEval (simpl). iExists γ. rewrite gcell_mr_nz //. by iFrame "Hreg Ha'".
      + iPureIntro. by constructor.
    - (* plain bytes *)
      rewrite gfbytes_bytes. iModIntro. iExists bs, v. iFrame. iSplit; [done|]. iSplit.
      { iPureIntro. intros i b Hi. apply list_lookup_fmap_Some in Hi as (b' & Hb' & [= ->]). done. }
      iIntros (l' bs' Hd') "Hbs'".
      have Hlen := decode_value_length _ _ _ Hd'. have Hlen' := decode_value_length _ _ _ Hdec.
      rewrite fb_mix_plain; [|lia]. rewrite gfbytes_bytes. iModIntro. iFrame.
      iSplit; [iApply gcells_lift|]. iPureIntro. by constructor.
    - (* a tuple: its fields *)
      destruct (mty_wf_tuple_inv _ _ _ Hwf) as (Hdisj & Hin & Hwfs & _).
      rewrite gcells_tuple_zip; [|done].
      iMod (gopen_fields Reg k R fs fvs fbs A l with "Ctx Auth Toks Hfb Hc")
        as (bs vs) "(Auth & Toks & Hbs & %Hbsp & Cl)"; [done|by rewrite Hlen|done..|].
      destruct Hbsp as (Hlenbs & Hlenvs & Hdecs & _ & Hag).
      iModIntro. iExists bs, (VTuple vs). iFrame "Auth Toks Hbs". iSplit.
      { iPureIntro. rewrite decode_value_tuple decide_True; [|lia]. apply fmap_Some_2.
        apply mapM_Some, Forall2_same_length_lookup. split; [done|]. intros ? ? ? ? ?. by eapply Hdecs. }
      iSplit; [done|].
      iIntros (l' bs' Hd') "Hbs'".
      move: Hd'. rewrite decode_value_tuple. case_decide as Hlen'; [|done].
      intros (vs' & Hvs' & [= <-])%fmap_Some_1. apply mapM_Some, Forall2_same_length_lookup in Hvs'.
      destruct Hvs' as [_ Hvs'].
      iMod ("Cl" with "[%] [%] Hbs'") as "(Hfb & Hc & %Hreps)"; [lia|done|].
      iModIntro. iFrame "Hfb". rewrite gcells_tuple_zip; [|done]. iFrame "Hc".
      iPureIntro. apply frepr_tuple; [rewrite fb_mix_length; lia|done|done|].
      intros i fb Hi Hnf. destruct (lookup_lt_is_Some_2 fbs i) as [fb0 Hfb0].
      { rewrite -(fb_mix_length fbs bs'); [|lia]. by eapply lookup_lt_Some. }
      destruct (Hpad i fb0 Hfb0 Hnf) as [b0 ->].
      destruct (lookup_lt_is_Some_2 bs' i) as [b' Hb'].
      { rewrite Hlen'. rewrite -Hlen. by eapply lookup_lt_Some. }
      rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb') in Hi. injection Hi as <-. by eexists.
    - (* an enum: its payload, as a single field *)
      have Hwf' := Hwf. apply mty_wf_enum_inv in Hwf' as ((Hvars & _ & _) & Hwfs & _).
      destruct (Forall_lookup_1 _ _ _ _ Hvars Hvm) as [Hszvm _]. simpl in Hszvm.
      have Hwfvm := Forall_lookup_1 _ _ _ _ Hwfs Hvm. simpl in Hwfvm.
      set fs := [(o, vm)].
      have Hdisj : fields_disjoint fs.
      { intros [|[]] [|[]] ??????; simpl; intros; simplify_eq; lia. }
      have Hnf : ∀ i, ¬ in_field fs i ↔ ¬ (o ≤ i < o + mty_size vm)%nat.
      { intros i. rewrite /fs /in_field. split.
        - intros Hi Hi'. apply Hi. exists (o, vm). split; [by left|done].
        - intros Hi (f & ->%elem_of_list_singleton & ?). simpl in *. lia. }
      have Hpad' : ∀ i fb, fbs !! i = Some fb → ¬ in_field fs i → is_plain fb.
      { intros i fb Hi Hi'%Hnf. by eapply Hpad. }
      iEval (rewrite gcells_enum Hvm) in "Hc".
      iMod (gopen_fields Reg k R fs [d] fbs A l with "Ctx Auth Toks Hfb [Hc]")
        as (bs vs) "(Auth & Toks & Hbs & %Hbsp & Cl)"; [done| | |done|done| |done|done|done| |].
      { rewrite /fs Forall_singleton /=. lia. }
      { rewrite /fs Forall_singleton. done. }
      { intros [|[]] f fvj; simpl; intros; simplify_eq. done. }
      { rewrite /= right_id. done. }
      destruct Hbsp as (Hlenbs & Hlenvs & Hdecs & Hpadbs & Hag).
      destruct vs as [|vd [|]]; simpl in Hlenvs; try lia.
      have Hvd := Hdecs 0%nat _ vd eq_refl eq_refl. simpl in Hvd.
      have Hdbs : decode_discr dc bs = Some t.
      { eapply (decode_discr_payload_open R vars dc sz al _ vm o tg fbs bs d vd);
          [done|exact Hvm|done|exact Hvd| |exact Hdc].
        intros i Hi. symmetry. apply Hpadbs, Hnf, Hi. }
      iModIntro. iExists bs, (VVariant t vd). iFrame "Auth Toks Hbs". iSplit.
      { iPureIntro. rewrite decode_value_enum decide_True; [|lia]. rewrite Hdbs /=.
        rewrite decide_True //. by rewrite Hvm /= Hvd. }
      iSplit; [done|].
      iIntros (l' bs' Hd') "Hbs'".
      move: Hd'. rewrite decode_value_enum. case_decide as Hlen'; [|done].
      destruct (decode_discr dc bs') as [t'|] eqn:Ht'; simpl; [|done].
      case_decide; [|done]. destruct (vars !! Z.to_nat t') as [vv|] eqn:Hvm'; simpl; [|done].
      intros (vd' & Hvd' & [= <- <-])%fmap_Some_1. rewrite Hvm in Hvm'. injection Hvm' as <-.
      iMod ("Cl" with "[%] [%] Hbs'") as "(Hfb & Hc & %Hreps)"; [lia| |].
      { intros [|[]] f vj; simpl; intros; simplify_eq. done. }
      iModIntro. iFrame "Hfb". iSplitL "Hc".
      { rewrite Hvm. iDestruct "Hc" as "[$ _]". }
      have Hplain : ∀ i fb, fb_mix fbs bs' !! i = Some fb → ¬ (o ≤ i < o + mty_size vm)%nat →
        ∃ b, fb = inr b ∧ bs' !! i = Some b.
      { intros i fb Hi Hge. destruct (lookup_lt_is_Some_2 fbs i) as [fb0 Hfb0].
        { rewrite -(fb_mix_length fbs bs'); [|lia]. by eapply lookup_lt_Some. }
        destruct (Hpad i fb0 Hfb0 Hge) as [b0 ->].
        destruct (lookup_lt_is_Some_2 bs' i) as [b' Hb'].
        { rewrite Hlen'. rewrite -Hlen. by eapply lookup_lt_Some. }
        rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb') in Hi. injection Hi as <-. by eexists. }
      have Hrpm : reads_plain dc (fb_mix fbs bs').
      { intros offset it j fb Hr Hj Hfb. destruct (lookup_lt_is_Some_2 fbs j) as [fb0 Hfb0].
        { rewrite -(fb_mix_length fbs bs'); [|lia]. by eapply lookup_lt_Some. }
        destruct (Hrp offset it j fb0 Hr Hj Hfb0) as [b0 ->].
        destruct (lookup_lt_is_Some_2 bs' j) as [b' Hb'].
        { rewrite Hlen'. rewrite -Hlen. by eapply lookup_lt_Some. }
        rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb') in Hfb. injection Hfb as <-. by eexists. }
      iPureIntro. eapply (frepr_enum R vars dc sz al _ t vm o tg d).
      + rewrite fb_mix_length; lia.
      + rewrite -Ht'. apply decode_discr_plain_eq; [done| |].
        * rewrite fb_mix_length; lia.
        * intros j b Hj. destruct (lookup_lt_is_Some_2 fbs j) as [fb0 Hfb0].
          { rewrite -(fb_mix_length fbs bs'); [|lia]. by eapply lookup_lt_Some. }
          destruct (lookup_lt_is_Some_2 bs' j) as [b' Hb'].
          { rewrite Hlen'. rewrite -Hlen. by eapply lookup_lt_Some. }
          rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb') in Hj.
          destruct fb0; simplify_eq/=. done.
      + done.
      + done.
      + exact (Hreps 0%nat _ d eq_refl eq_refl).
      + intros i fb Hi Hge. destruct (Hplain i fb Hi Hge) as (b & -> & _). by eexists.
      + done.
    - (* a union: its cell entries, as the fields of a tuple; the chunks are kept *)
      destruct (mty_wf_union_inv _ _ _ _ Hwf) as ((Hbd & _ & Hchb) & Hwfs & _).
      have Hlu := Forall2_length _ _ _ Hufs.
      have Hufs_in : ∀ j f, ufs !! j = Some f → f ∈ fs.
      { intros j f Hj. destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hj) as (e & _ & Hef).
        by eapply elem_of_list_lookup_2. }
      have Hgc : ∀ l0 cs0, gcells l0 (MUnion fs chs sz al) (FVUnion cs0 ces) ⊣⊢
          [∗ list] j ↦ p ∈ zip ufs ces.*2, gcells (l0 +ₗ Z.of_nat p.1.1) p.1.2 p.2.
      { intros l0 cs0. rewrite gcells_union. apply big_sepL_same_length.
        { rewrite length_zip_with length_fmap. lia. }
        intros j e p He Hp. apply lookup_zip_with_Some in Hp as ([o fm] & fv' & -> & Hf & Hfv').
        rewrite list_lookup_fmap He in Hfv'. injection Hfv' as <-.
        by rewrite (Forall2_lookup_lr _ _ _ _ _ _ Hufs He Hf). }
      rewrite Hgc.
      iMod (gopen_fields Reg k R ufs ces.*2 fbs A l with "Ctx Auth Toks Hfb Hc")
        as (bs vs) "(Auth & Toks & Hbs & %Hbsp & Cl)"; [done| | |by rewrite length_fmap|done| |done..|].
      { apply Forall_lookup. intros j f Hj. destruct (elem_of_list_lookup_1 _ _ (Hufs_in j f Hj)) as [k' Hk'].
        have := Forall_lookup_1 _ _ _ _ Hbd Hk'. simpl. lia. }
      { apply Forall_lookup. intros j f Hj. destruct (elem_of_list_lookup_1 _ _ (Hufs_in j f Hj)) as [k' Hk'].
        exact (Forall_lookup_1 _ _ _ _ Hwfs Hk'). }
      { intros j f fvj Hf Hfvj. apply list_lookup_fmap_Some in Hfvj as (e & He & ->).
        exact (IH j e f He Hf). }
      destruct Hbsp as (Hlenbs & Hlenvs & Hdecs & Hpadbs & Hag).
      iModIntro. iExists bs, (VUnion (union_chunks chs bs)). iFrame "Auth Toks Hbs". iSplit.
      { iPureIntro. rewrite /= decide_True //. lia. }
      iSplit; [done|]. iIntros (l' bs' Hd') "Hbs'".
      move: Hd'. rewrite /=. case_decide as Hlen'; [|done]. intros [= Hch].
      have Hagree : ∀ p, in_ranges chs p → bs' !! p = bs !! p.
      { intros p ([o n] & Hr & Hp)%Exists_exists. apply elem_of_list_lookup in Hr as [k' Hk'].
        have Hk2 : union_chunks chs bs' !! k' = union_chunks chs bs !! k' by rewrite Hch.
        rewrite /union_chunks !list_lookup_fmap Hk' /= in Hk2.
        injection Hk2 as Hsl. rewrite /in_range /= in Hp.
        have Hp2 : list_slice o n bs' !! (p - o)%nat = list_slice o n bs !! (p - o)%nat by rewrite Hsl.
        rewrite !lookup_list_slice decide_True in Hp2; [|lia].
        rewrite (_ : (o + (p - o) = p)%nat) in Hp2; [|lia]. rewrite decide_True in Hp2; [done|lia]. }
      iMod ("Cl" with "[%] [%] Hbs'") as "(Hfb & Hc & %Hreps)"; [lia| |].
      { intros j f vj Hf Hvj. rewrite -(Hdecs j f vj Hf Hvj). apply decode_used.
        { apply length_list_slice_eq. lia. }
        intros p Hp. rewrite !lookup_list_slice. case_decide; [|done]. apply Hagree.
        destruct (Forall2_lookup_r _ _ _ _ _ Hufs Hf) as (e & He & _).
        destruct (lookup_lt_is_Some_2 ces.*2 j) as [fvj Hfvj]; [rewrite length_fmap; by eapply lookup_lt_Some|].
        apply list_lookup_fmap_Some in Hfvj as (e' & He' & _). rewrite He in He'. injection He' as <-.
        destruct (Hce j e f He Hf) as [_ Hcov].
        apply (ranges_sub_spec (shift_ranges f.1 (mty_used f.2))); [done|].
        apply in_ranges_shift. by exists p. }
      have Hfc : fchunks chs (fb_mix fbs bs') = fchunks chs fbs.
      { rewrite /fchunks. apply list_fmap_ext=> k' [o n] Hk'. apply list_eq=> p. simpl.
        rewrite !lookup_list_slice. case_decide; [|done].
        have Hb := Forall_lookup_1 _ _ _ _ Hchb Hk'. simpl in Hb.
        destruct (lookup_lt_is_Some_2 fbs (o + p)) as [fb Hfb]; [lia|].
        destruct (lookup_lt_is_Some_2 bs' (o + p)) as [b' Hb']; [lia|].
        rewrite (fb_mix_lookup _ _ _ _ _ Hfb Hb') Hfb. destruct fb as [c|b]; [done|].
        have Hin : in_ranges chs (o + p).
        { apply Exists_exists. exists (o, n). split; [by eapply elem_of_list_lookup_2|]. rewrite /in_range /=. lia. }
        have := Hagree _ Hin. rewrite Hb' (Hag _ _ Hfb). by intros [= ->]. }
      iModIntro. rewrite -Hfc. iFrame "Hfb". iSplitL "Hc".
      { iEval (rewrite -(Hgc l' (fchunks chs fbs))) in "Hc". iExact "Hc". }
      iPureIntro.
      apply (frepr_union _ _ _ _ _ _ _ ufs); [rewrite fb_mix_length; lia|done|done|done|done| |].
      + intros j e f He Hf. apply (Hreps j f e.2 Hf).
        by rewrite list_lookup_fmap He.
      + intros i fb Hi Hnf. destruct (lookup_lt_is_Some_2 fbs i) as [fb0 Hfb0].
        { rewrite -(fb_mix_length fbs bs'); [|lia]. by eapply lookup_lt_Some. }
        destruct (Hpad i fb0 Hfb0 Hnf) as [b0 ->].
        destruct (lookup_lt_is_Some_2 bs' i) as [b' Hb'].
        { apply lookup_lt_Some in Hfb0. lia. }
        rewrite (fb_mix_lookup _ _ _ _ _ Hfb0 Hb') in Hi. injection Hi as <-. by eexists.
  Qed.
End gcells_open.

(** ** Replacing a plain sub-value *)

(** [fv_repl m fv o m' fvo fv' fvn]: [fvn] is [fv] with its sub-value [fvo] at [o] (of type
    [m']) replaced by [fv'] (as [fv_upd], remembering the old sub-value). *)
Inductive fv_repl : mty → FValue → nat → mty → FValue → FValue → FValue → Prop :=
| fv_repl_here m fvo fv' : fv_repl m fvo 0 m fvo fv' fv'
| fv_repl_field fs sz al fvs k offset fm fvk o m' fvo fv' fvk' :
    fs !! k = Some (offset, fm) → fvs !! k = Some fvk → fv_repl fm fvk o m' fvo fv' fvk' →
    fv_repl (MTuple fs sz al) (FVTuple fvs) (offset + o) m' fvo fv' (FVTuple (<[k := fvk']> fvs))
| fv_repl_payload vars dc sz al t d vm offset tg o m' fvo fv' d' :
    vars !! Z.to_nat t = Some (vm, offset, tg) → fv_repl vm d o m' fvo fv' d' →
    fv_repl (MEnum vars dc sz al) (FVVariant t d) (offset + o) m' fvo fv' (FVVariant t d').

Lemma fv_repl_upd m fv o m' fvo fv' fvn : fv_repl m fv o m' fvo fv' fvn → fv_upd m fv o m' fv' fvn.
Proof. induction 1; econstructor; eauto. Qed.
Lemma fv_repl_sub m fv o m' fvo fv' fvn : fv_repl m fv o m' fvo fv' fvn → fv_sub m fv o m' fvo.
Proof. induction 1; econstructor; eauto. Qed.
Lemma fv_sub_repl m fv o m' fvo fv' : fv_sub m fv o m' fvo → ∃ fvn, fv_repl m fv o m' fvo fv' fvn.
Proof. induction 1; naive_solver eauto using fv_repl. Qed.
Lemma fv_sub_repl_refl m fv o m' fvo : fv_sub m fv o m' fvo → fv_repl m fv o m' fvo fvo fv.
Proof.
  induction 1 as [|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH|]; [constructor| |by econstructor].
  rewrite -{2}(list_insert_id fvs k fvk) //. by econstructor.
Qed.

Section gcells_api.
  Context `{!typeG Σ}.
  Implicit Types (l : thin_ptr) (m : mty) (fv : FValue) (fbs : list (positive + abyte)).
  Notation gca γ l := (gmb_a (S:=thin_ptr) (T:=FValue) γ l).

  (** *** Cells in transit

  The cells of a value that has been loaded by a typed move ([gcont_open]), with the value
  [v] that the move loaded: bytes [bs'] at any location [l'] that decode to [v] give back the
  exact contents at [l']: the cells at their new locations, at the canonical labels of [fv],
  with the plain bytes of [bs'] ([fb_mix (fv_fbytes m fv) bs']). For a value without cells,
  [v] is its MiniRust value ([gtransit_lift_inv]), and a fancy value without cells is that of
  a MiniRust value ([gtransit_nocells]). The fancy value has no trait-object tags
  ([fv_nodyn]): it is represented. *)
  Definition gtransit m fv (v : Value) : iProp Σ :=
    ⌜val_wf m v ∧ ∀ w0, fv = fv_lift w0 → v = w0⌝ ∗
    ⌜fv_nodyn fv ∧ (fv_cells fv = [] → ∃ w0, fv = fv_lift w0)⌝ ∗
    ∀ l' bs', ⌜decode_value m bs' = Some v⌝ -∗ l' ↦b bs' ={lazyE}=∗
      gcont_c m l' fv (fb_mix (fv_fbytes m fv) bs').

  Lemma gtransit_lift m w : val_wf m w → ⊢ gtransit m (fv_lift w) w.
  Proof.
    iIntros (Hw). iSplit. { iPureIntro. split; [done|]. by intros w0 ?%fv_lift_inj. }
    iSplit; [iPureIntro; split; [apply fv_nodyn_lift|by eexists]|].
    iIntros (l' bs' Hd) "Hbs !>". rewrite fv_fbytes_lift fb_mix_plain.
    - by iApply gcont_c_of_bytes.
    - by rewrite length_encode_value (decode_value_length _ _ _ Hd).
  Qed.

  Lemma gtransit_lift_inv m w0 w : gtransit m (fv_lift w0) w -∗ ⌜w = w0⌝.
  Proof. iIntros "[[_ %H] _]". iPureIntro. by apply H. Qed.

  Lemma gtransit_wf m fv w : gtransit m fv w -∗ ⌜val_wf m w⌝.
  Proof. by iIntros "[[% _] _]". Qed.

  Lemma gtransit_nodyn m fv w : gtransit m fv w -∗ ⌜fv_nodyn fv⌝.
  Proof. by iIntros "[_ [[% _] _]]". Qed.

  Lemma gtransit_nocells m fv w : gtransit m fv w -∗ ⌜fv_cells fv = [] → ∃ w0, fv = fv_lift w0⌝.
  Proof. by iIntros "[_ [[_ %] _]]". Qed.

  (** The deep opening, with the registry: it moves all the cells of [fv] (and the cells
      nested in them); the location [l] then holds plain bytes that decode at [m], to a value
      that agrees with [fv] outside its cells ([fv_agree]). *)
  Lemma gcont_open E l m fv :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m →
    gcells_ctx -∗ £ 1 -∗ gcont l m fv ={E}=∗
      ∃ bs v, l ↦b bs ∗ ⌜decode_value m bs = Some v⌝ ∗ ⌜fv_agree m fv v⌝ ∗ gtransit m fv v.
  Proof.
    iIntros (HE Hwf) "#GC Lc C".
    iDestruct "C" as (R fbs) "(Hfb & [%Hrep %HR] & Hc)".
    destruct (decide (fv_cells fv = [])) as [Hnc|Hc].
    { destruct (fv_nocells_lift _ _ _ _ Hrep Hnc) as [w0 ->].
      iDestruct (gcont_lift_bytes with "[Hfb Hc]") as (bs) "[Hbs %Hd]".
      { iExists R, fbs. by iFrame. }
      iModIntro. iExists bs, w0. iFrame "Hbs". iSplit; [done|].
      iSplit; [iPureIntro; apply fv_agree_refl|].
      iApply gtransit_lift. by eapply decode_value_wf. }
    iDestruct "GC" as "[GCi _]".
    iInv "GCi" as (Reg) "[>Auth Ctx]" "Hcl".
    iMod (lc_fupd_elim_later with "Lc Ctx") as "#Ctx".
    iMod (fupd_mask_subseteq lazyE) as "Hclm".
    { have := lazyE_gcellsN. set_solver. }
    iMod (gopen_rec Reg (size Reg) R m fbs fv HR Hrep [] l Hwf with "Ctx Auth [] Hfb Hc")
      as (bs v) "(Auth & _ & Hbs & %Hd & %Hfa & Cl)".
    { constructor. } { by intros ? ?%elem_of_nil. } { simpl. lia. } { by rewrite /gtoks. }
    iMod "Hclm" as "_". iMod ("Hcl" with "[Auth]") as "_".
    { iNext. iExists Reg. iFrame "Auth Ctx". }
    iModIntro. iExists bs, v. iFrame "Hbs". iSplit; [done|].
    iSplit; [iPureIntro; by eapply frepr_fv_agree|]. iSplit.
    { iPureIntro. split; [by eapply decode_value_wf|]. intros w0 ->. by rewrite fv_cells_lift in Hc. }
    iSplit; [iPureIntro; split; [by eapply frepr_nodyn|done]|].
    iIntros (l' bs' Hd') "Hbs'". iMod ("Cl" with "[//] Hbs'") as "(Hfb & Hc & %Hrep')".
    iModIntro. iApply (gcont_c_canon _ _ _ (fb_mix fbs bs')); [done| |by apply fb_mix_lookup_inr|].
    { rewrite fb_mix_length // (decode_value_length _ _ _ Hd') (frepr_length _ _ _ _ HR Hrep) //. }
    iExists R. by iFrame.
  Qed.

  (** The registry, opened, for several deep openings in one step ([gcells_open_with]). *)
  Definition greg_open (Reg : gmap positive (gmb_name * mty)) : iProp Σ :=
    greg_ctx Reg ∗ ghost_map_auth gcells_name 1 Reg.

  Lemma gcells_open_with E (P Q : iProp Σ) :
    lazyE ∪ ↑gcellsN ⊆ E →
    gcells_ctx -∗ £ 1 -∗ (∀ Reg, greg_open Reg -∗ P ={lazyE}=∗ greg_open Reg ∗ Q) -∗ P ={E}=∗ Q.
  Proof.
    iIntros (HE) "#GC Lc HPQ P".
    iDestruct "GC" as "[GCi _]".
    iInv "GCi" as (Reg) "[>Auth Ctx]" "Hcl".
    iMod (lc_fupd_elim_later with "Lc Ctx") as "#Ctx".
    iMod (fupd_mask_subseteq lazyE) as "Hclm". { have := lazyE_gcellsN. set_solver. }
    iMod ("HPQ" $! Reg with "[$Ctx $Auth] P") as "[[_ Auth] Q]".
    iMod "Hclm" as "_". iMod ("Hcl" with "[Auth]") as "_". { iNext. iExists Reg. iFrame "Auth Ctx". }
    by iModIntro.
  Qed.

  (** Dropping the cells of contents (e.g. to overwrite or free their memory): they are
      moved out, and their contents leaked. *)
  Lemma gcont_forget_open_dec Reg l m fv :
    mty_wf m → greg_open Reg -∗ gcont l m fv ={lazyE}=∗
      greg_open Reg ∗ ∃ bs v, l ↦b bs ∗ ⌜decode_value m bs = Some v⌝.
  Proof.
    iIntros (Hwf) "[#Ctx Auth] (%R & %fbs & Hfb & [%Hrep %HR] & Hc)".
    iMod (gopen_rec Reg (size Reg) R m fbs fv HR Hrep [] l Hwf with "Ctx Auth [] Hfb Hc")
      as (bs v) "(Auth & _ & Hbs & %Hd & _ & _)".
    { constructor. } { by intros ? ?%elem_of_nil. } { simpl. lia. } { by rewrite /gtoks. }
    iModIntro. iFrame "Ctx Auth". iExists bs, v. by iFrame.
  Qed.

  Lemma gcont_forget_open Reg l m fv :
    mty_wf m → greg_open Reg -∗ gcont l m fv ={lazyE}=∗
      greg_open Reg ∗ ∃ bs, l ↦b bs ∗ ⌜length bs = mty_size m⌝.
  Proof.
    iIntros (Hwf) "O C". iMod (gcont_forget_open_dec with "O C") as "[$ (%bs & %v & Hbs & %Hd)]";
      [done|].
    iModIntro. iExists bs. iFrame. iPureIntro. by eapply decode_value_length.
  Qed.

  Lemma gcont_forget E l m fv :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m →
    gcells_ctx -∗ £ 1 -∗ gcont l m fv ={E}=∗ ∃ bs, l ↦b bs ∗ ⌜length bs = mty_size m⌝.
  Proof.
    iIntros (HE Hwf) "#GC Lc C". iApply (gcells_open_with with "GC Lc [] C"); [done|].
    iIntros (Reg) "O C". by iApply (gcont_forget_open with "O C").
  Qed.

  Lemma gtransit_close E l' m fv v bs' :
    lazyE ⊆ E → decode_value m bs' = Some v →
    gtransit m fv v -∗ l' ↦b bs' ={E}=∗ gcont l' m fv.
  Proof.
    iIntros (HE Hd) "[_ [_ Cl]] Hbs". iApply (fupd_mask_mono lazyE); [done|].
    iMod ("Cl" with "[//] Hbs") as "C". by iApply gcont_of_c.
  Qed.

  (** Contents of nonzero size give the allocation witness of their location. *)
  Lemma gcont_wit l m fv : gcont l m fv ⊢ gcont l m fv ∗ gcell_wit m l.
  Proof.
    iIntros "(%R & %fbs & Hfb & [%Hrep %HR] & Hc)". rewrite /gcell_wit.
    case_decide as Hz; [iSplitL; [iExists R, fbs; by iFrame|done]|].
    iDestruct (gfbytes_in_alloc with "Hfb") as "[Hfb $]".
    - intros ->. have Hl := frepr_length _ _ _ _ HR Hrep. simpl in Hl. lia.
    - iExists R, fbs. by iFrame.
  Qed.

  (** *** Cells: create, destroy, access by the owner of both sides *)

  Lemma gcont_cell l m g γ :
    gcell_reg g γ (mty_erase m) -∗ gcell_mr γ m l -∗ gcell_wit m l -∗ gcont l m (FVCell g).
  Proof.
    iIntros "#Hreg Ha #Hw". iDestruct (gcell_reg_never with "Hreg") as %Hnv.
    iExists {[g := (mty_erase m, replicate (mty_size m) g)]}, (inl <$> replicate (mty_size m) g).
    iSplitR.
    { rewrite /gcell_wit. case_decide as Hz; [by rewrite Hz|].
      rewrite gfbytes_cells //. by destruct (mty_size m). }
    iSplit.
    - iPureIntro. split.
      + constructor. by rewrite lookup_singleton.
      + intros g' m' cs. rewrite lookup_singleton_Some. intros [<- [= <- <-]].
        by rewrite mty_size_erase.
    - iEval (simpl). iExists γ. by iFrame "Hreg Ha".
  Qed.

  Lemma gcont_cell_inv l m g :
    gcont l m (FVCell g) -∗ ∃ γ, gcell_reg g γ (mty_erase m) ∗ gcell_mr γ m l ∗ gcell_wit m l.
  Proof.
    iIntros "C". iDestruct (gcont_wit with "C") as "[(%R & %fbs & _ & _ & Hc) $]".
    by iEval (simpl) in "Hc".
  Qed.

  (** Contents are never of an uninhabited type [never_mty a]. *)
  Lemma gcont_never l m fv : gcont l m fv -∗ ⌜∀ a, m ≠ never_mty a⌝.
  Proof.
    iIntros "(%R & %fbs & _ & [%Hrep %HR] & _)". iPureIntro. intros a ->.
    by eapply frepr_never_false.
  Qed.

  (** The contents of a value at its MiniRust type are those of its untagged fancy value: a
      value tagged as a trait object has an unsized type, which has no contents. *)
  Lemma gcont_syn_top {𝔄} l (x: ~~𝔄) fv :
    syn_fval x = Some fv → gcont l (syn_mty 𝔄) (fv_top fv) ⊣⊢ gcont l (syn_mty 𝔄) fv.
  Proof.
    intros Hx. destruct (syn_fval_top_or x fv Hx) as [->|Hk]; [done|].
    rewrite syn_kind_pmeta in Hk. destruct (syn_mty_unsized 𝔄) as [a Ha].
    { intros Hs. by rewrite syn_kind_sized in Hk. }
    rewrite Ha. iSplit; iIntros "C"; iDestruct (gcont_never with "C") as %H; by destruct (H a).
  Qed.

  (** Zero-sized contents give a value of no bytes (by a deep opening, which is closed at
      once): the fact recorded by the registry for a zero-sized cell ([gcell_create]). *)
  Lemma gcont_zst_decode E l m fv :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m →
    gcells_ctx -∗ £ 1 -∗ gcont l m fv ={E}=∗
      gcont l m fv ∗ ⌜mty_size m = 0 → ∃ v, decode_value m [] = Some v⌝.
  Proof.
    iIntros (HE Hwf) "#GC Lc C".
    destruct (decide (mty_size m = 0)) as [Hz|Hnz]; last first.
    { iModIntro. iFrame "C". iPureIntro. lia. }
    iApply (gcells_open_with with "GC Lc [] C"); [done|].
    iIntros (Reg) "[#Ctx Auth] (%R & %fbs & Hfb & [%Hrep %HR] & Hc)".
    iMod (gopen_rec Reg (size Reg) R m fbs fv HR Hrep [] l Hwf with "Ctx Auth [] Hfb Hc")
      as (bs v) "(Auth & _ & Hbs & %Hd & _ & Cl)".
    { constructor. } { by intros ? ?%elem_of_nil. } { simpl. lia. } { by rewrite /gtoks. }
    have Hl := decode_value_length _ _ _ Hd. rewrite Hz in Hl.
    iMod ("Cl" with "[//] Hbs") as "(Hfb & Hc & %Hrep')".
    iModIntro. iFrame "Ctx Auth". iSplitL; [iExists R, _; by iFrame|].
    iPureIntro. intros _. destruct bs; [by exists v|done].
  Qed.

  (** (L0) Creation ([PCell::new]): the contents at [l] become a cell, an instance with
      bytes mask [lazyB], registered as [g]. The location then holds the cell
      itself ([gcont l m (FVCell g)], i.e. the move right if the cell is not zero-sized), and
      the permission [gcell_perm] is returned. A zero-sized instance is placed at
      [gcell_zloc] (its contents are moved there, [gcont_zst_thin_ptr]). *)
  Lemma gcell_create E l m fv k :
    ↑gcellsN ⊆ E → (mty_size m = 0 → ∃ v, decode_value m [] = Some v) →
    gcells_ctx -∗ gcont l m fv ={E}=∗ ∃ g γ, ⌜gmb_bmask γ = lazyB ∧ pcell_key g = k⌝ ∗
      gcell_reg g γ (mty_erase m) ∗ gmb_inv (gcont_c (mty_erase m)) γ ∗ gcell_perm γ m fv ∗
      gcont l m (FVCell g).
  Proof.
    iIntros (HE Hdz) "#GC C". iDestruct (gcont_never with "C") as %Hnv.
    iDestruct (gcont_wit with "C") as "[C #Hw]".
    set s := if decide (mty_size m = 0) then gcell_zloc else l.
    iAssert (gmb_c (gcont_c (mty_erase m)) s fv) with "[C]" as "C".
    { rewrite -gcont_c_ex gcont_erase /s. case_decide; [by iApply gcont_zst_thin_ptr|done]. }
    iDestruct "GC" as "[GCi _]".
    iInv "GCi" as (Reg) "[>Auth Ctx]" "Hcl".
    (* the key of the [a] side of the instance is a fresh id that encodes [k] *)
    iMod (gmb_create_key (gcont_c (mty_erase m)) _ lazyB (λ g, g ∉ dom Reg ∧ pcell_key g = k) s fv
      with "C") as (γ) "([%Hb [%Hgd %Hlen]] & #GI & Ha & Hb)".
    { rewrite /lazyB /gmbN /uniqN /NllftUsr /prophN /Nllft. solve_ndisj. }
    { intros xs. destruct (pcell_key_fresh (dom Reg ∪ list_to_set xs) k) as (g & Hg & Hl).
      exists g. set_solver. }
    set g := gmb_a_name γ.
    have Hg : Reg !! g = None by apply not_elem_of_dom.
    iMod (ghost_map_insert_persist g (γ, mty_erase m) with "Auth") as "[Auth #Hreg]"; [done|].
    iMod ("Hcl" with "[Auth Ctx]") as "_".
    { iNext. iExists (<[g := (γ, mty_erase m)]> Reg). iFrame "Auth". rewrite /greg_ctx big_sepM_insert //.
      iFrame "Ctx". by iFrame "GI". }
    iAssert (gcell_reg g γ (mty_erase m)) as "#Hreg'".
    { iFrame "Hreg". iPureIntro. split_and!; [|done|].
      - intros a Ha. exact (Hnv a (mty_erase_never_inv _ _ Ha)).
      - rewrite mty_size_erase decode_value_erase. done. }
    iModIntro. iExists g, γ. iSplit; [done|]. iSplitR; [iExact "Hreg'"|]. iFrame "GI".
    rewrite /gcell_perm /s. case_decide.
    - iFrame "Ha Hb". iApply (gcont_cell with "Hreg' [] Hw"). by iApply gcell_mr_zst_intro.
    - iFrame "Hb". iApply (gcont_cell with "Hreg' [Ha] Hw"). by rewrite gcell_mr_nz.
  Qed.

  (** (L0) Destruction ([PCell::into_inner]). *)
  Lemma gcell_destroy E l m g γ fv :
    ↑Nllft ⊆ E →
    gcell_reg g γ (mty_erase m) -∗ gmb_inv (gcont_c (mty_erase m)) γ -∗ gcont l m (FVCell g) -∗
      gcell_perm γ m fv ={E}=∗ gcont l m fv.
  Proof.
    iIntros (HE) "#Hreg #GI C P". iDestruct (gcont_cell_inv with "C") as (γ') "(Hreg' & Ha & #Hw)".
    iDestruct (gcell_reg_agree with "Hreg Hreg'") as %[<- _].
    rewrite /gcell_perm /gcell_mr. case_decide as Hz.
    - iDestruct "P" as "[Ha' Hb]".
      iMod (gmb_destroy (gcont_c (mty_erase m)) with "GI Ha' Hb") as "C"; [done|].
      rewrite -(gcont_c_ex gcell_zloc (mty_erase m) fv) gcont_erase.
      by iApply (gcont_zst_thin_ptr with "C").
    - rewrite -(gcont_erase l m fv) gcont_c_ex.
      by iMod (gmb_destroy (gcont_c (mty_erase m)) with "GI Ha P") as "C".
  Qed.

  (** Access by the owner of the cell and of its permission: the contents can be changed. *)
  Lemma gcell_acc E l m g γ fv :
    ↑Nllft ⊆ E →
    gcell_reg g γ (mty_erase m) -∗ gmb_inv (gcont_c (mty_erase m)) γ -∗ gcont l m (FVCell g) -∗
      gcell_perm γ m fv ={E}=∗
      gcont l m fv ∗ (∀ fv', gcont l m fv' ={E}=∗ gcont l m (FVCell g) ∗ gcell_perm γ m fv').
  Proof.
    iIntros (HE) "#Hreg #GI C P". iDestruct (gcont_cell_inv with "C") as (γ') "(Hreg' & Ha & #Hw)".
    iDestruct (gcell_reg_agree with "Hreg Hreg'") as %[<- _].
    rewrite /gcell_perm /gcell_mr. case_decide as Hz.
    - iDestruct "P" as "[Ha' Hb]".
      iMod (gmb_acc (gcont_c (mty_erase m)) with "GI Ha' Hb") as "[C Cl]"; [done|].
      rewrite -(gcont_c_ex gcell_zloc (mty_erase m) fv) gcont_erase.
      iDestruct (gcont_zst_thin_ptr _ _ l with "C") as "$"; [done|].
      iIntros "!>" (fv') "C". iDestruct (gcont_zst_thin_ptr _ _ gcell_zloc with "C") as "C"; [done|].
      rewrite -(gcont_erase gcell_zloc m fv') gcont_c_ex.
      iMod ("Cl" $! gcell_zloc fv' with "C") as "[Ha' $]". iFrame "Ha'".
      iModIntro. iApply (gcont_cell with "Hreg [] Hw"). by iApply gcell_mr_zst_intro.
    - iMod (gmb_acc (gcont_c (mty_erase m)) with "GI Ha P") as "[C Cl]"; [done|].
      rewrite -(gcont_c_ex l (mty_erase m) fv) gcont_erase. iFrame "C".
      iIntros "!>" (fv') "C". rewrite -(gcont_erase l m fv') gcont_c_ex.
      iMod ("Cl" $! l fv' with "C") as "[Ha $]".
      iModIntro. iApply (gcont_cell with "Hreg [Ha] Hw"). by rewrite /gcell_mr decide_False.
  Qed.

  (** (L2) Shared access: guards of the move right and of the permission give a guard of
      the contents, with the half of the pin of their fancy bytes. *)
  Lemma gcell_share G F n γ l m fv :
    ↑NllftUsr2 ⊆ F →
    gmb_inv (gcont_c m) γ -∗ (G &&{F; n}&&> gca γ l) -∗ (G &&{F; n}&&> gmb_b γ fv) -∗
      (G &&{F; n}&&> ∃ fbs, gcont_c m l fv fbs ∗ gmb_pin γ fbs).
  Proof. iIntros (?) "GI Ga Gb". by iApply (gmb_share (gcont_c m) with "GI Ga Gb"). Qed.

  (** (L2f) A freeze of the contents of a cell at [κ] ([gmb_freeze]), and the frozen share:
      a guard of the contents at fixed fancy bytes. *)
  Lemma gcell_freeze E G γ κ l m fv n :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv (gcont_c m) γ -∗ (@[κ] &&{↑NllftG; n}&&> gca γ l) -∗
    (@[κ] &&{↑NllftG; n}&&> gmb_b γ fv) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    £ n -∗ £ (1 + n) ={E}=∗ G ∗ ∃ q fbs, @[κ] &&{↑NllftG; 1}&&> gmb_snap γ q fbs.
  Proof.
    iIntros (??) "LFT GI Ga Gb Gk G Lc Pre".
    iApply (gmb_freeze (gcont_c m) with "LFT GI Ga Gb Gk G Lc Pre"); done.
  Qed.

  Lemma gcell_share_frz G F n γ l m fv q fbs :
    ↑NllftUsr2 ⊆ F →
    gmb_inv (gcont_c m) γ -∗ (G &&{F; n}&&> gca γ l) -∗ (G &&{F; n}&&> gmb_b γ fv) -∗
    (G &&{F; n}&&> gmb_snap γ q fbs) -∗ (G &&{F; n}&&> gcont_c m l fv fbs).
  Proof. iIntros (?) "GI Ga Gb Gs". by iApply (gmb_share_frz (gcont_c m) with "GI Ga Gb Gs"). Qed.

  (** The placement of the instance of a cell of type [m] at [l]: [l], or [gcell_zloc] for a
      zero-sized cell. The guards of the move right in the bytes ([gcell_mr]) and of the
      permission ([gcell_perm]) give the guards of both sides of the instance there. *)
  Definition gcell_thin_ptr m l : thin_ptr := if decide (mty_size m = 0) then gcell_zloc else l.

  Lemma gcell_perm_guards G F n γ m l fv :
    (G &&{F; n}&&> gcell_mr γ m l) -∗ (G &&{F; n}&&> gcell_perm γ m fv) -∗
    (G &&{F; n}&&> gca γ (gcell_thin_ptr m l)) ∗ (G &&{F; n}&&> gmb_b γ fv).
  Proof.
    rewrite /gcell_thin_ptr /gcell_mr /gcell_perm. case_decide; iIntros "#Ga #Gp".
    - iSplit; [iApply (guards_weaken_rhs_sep_l with "Gp")|iApply (guards_weaken_rhs_sep_r with "Gp")].
    - by iSplit.
  Qed.

  Lemma gcont_c_thin_ptr m l fv fbs : gcont_c m (gcell_thin_ptr m l) fv fbs ⊣⊢ gcont_c m l fv fbs.
  Proof.
    rewrite /gcell_thin_ptr. case_decide; [|done].
    iSplit; iIntros "C"; by iApply (gcont_c_zst_thin_ptr with "C").
  Qed.

  (** (L3) Mutable access: a lend of the contents, with a share guard at step-index [0]
      (the lend prepays a credit for the moves). *)
  Lemma gcell_lend E γ κ l m :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv (gcont_c m) γ -∗ (@[κ] &&{↑NllftG}&&> gca γ l) -∗ £ 1 -∗
    &{κ} (∃ fv, gmb_b γ fv) -∗ @[κ] ={E}=∗ &{κ} (∃ fv, gcont l m fv) ∗ @[κ].
  Proof.
    iIntros (HE) "#LFT #GI #Ga Lc Bor Alive".
    iMod (gmb_lend (gcont_c m) with "LFT GI Ga Lc Bor Alive") as "[Bor $]"; [done|].
    iModIntro. iApply (llftl_bor_iff with "[] Bor"). iIntros "!> !>".
    iSplit; iIntros "[%fv C]"; iExists fv; by rewrite gcont_c_ex.
  Qed.

  Lemma gcell_lend_guarded E G γ κ l m :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv (gcont_c m) γ -∗ (@[κ] &&{↑NllftG}&&> gca γ l) -∗ £ 1 -∗
    &{κ} (∃ fv, gmb_b γ fv) -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G ={E}=∗
      &{κ} (∃ fv, gcont l m fv) ∗ G.
  Proof.
    iIntros (HG HE) "#LFT #GI #Ga Lc Bor #Gk G".
    iMod (gmb_lend_guarded (gcont_c m) with "LFT GI Ga Lc Bor Gk G") as "[Bor $]"; [done|].
    iModIntro. iApply (llftl_bor_iff with "[] Bor"). iIntros "!> !>".
    iSplit; iIntros "[%fv C]"; iExists fv; by rewrite gcont_c_ex.
  Qed.

  (** (L3) with a predicate [Φ] of the logical contents, carried by the borrow (e.g. the
      ownership predicate of the type of the contents): the lender gets back the
      permission at the final contents, with [Φ] of them. *)
  Lemma gcell_lend_pred E γ κ l m (Φ : FValue → iProp Σ) :
    ↑Nllft ⊆ E →
    llft_ctx -∗ gmb_inv (gcont_c m) γ -∗ (@[κ] &&{↑NllftG}&&> gca γ l) -∗ £ 1 -∗
    &{κ} (∃ fv, gmb_b γ fv ∗ Φ fv) -∗ @[κ] ={E}=∗ &{κ} (∃ fv, gcont l m fv ∗ Φ fv) ∗ @[κ].
  Proof.
    iIntros (HE) "#LFT #GI #Ga Lc Bor Alive". iMod lc_zero as "Lc0".
    iMod (llftl_bor_acc_special with "LFT Bor Alive") as "(Fb & Tok & Close)"; first done.
    iMod (bi.later_exist_except_0 with "Fb") as (fv) "[>Fb Φ]".
    iMod (gmb_lend_start (gcont_c m) _ γ κ l fv 0 with "LFT GI Ga Lc0 Lc Tok Fb")
      as "[C Lent]"; [done|].
    iApply (fupd_mask_mono (↑Nllft)); first done.
    iApply ("Close" $! (∃ fv', gcont l m fv' ∗ Φ fv')%I with "[Lent C Φ]").
    iSplitR "C Φ"; last first. { iNext. iExists fv. rewrite gcont_c_ex. iFrame. }
    iNext. iIntros "[Q _]". iMod (bi.later_exist_except_0 with "Q") as (fv') "[>C Φ]".
    rewrite gcont_c_ex.
    iMod (gmb_lend_stop (gcont_c m) with "GI Lent C") as "[Fb $]".
    iModIntro. iNext. iExists fv'. iFrame.
  Qed.
End gcells_api.

(** ** Access to plain sub-values of owned contents (for borrows and owners) *)
Section gcells_sub.
  Context `{!typeG Σ}.
  Implicit Types (l : thin_ptr) (m : mty) (fv : FValue) (fbs : list (positive + abyte)).

  (** Replacing a plain sub-value by a plain one does not change the cells. *)
  Lemma gcells_repl l m fv o m' vo vn fvn :
    fv_repl m fv o m' (fv_lift vo) (fv_lift vn) fvn → gcells l m fvn ⊣⊢ gcells l m fv.
  Proof.
    intros Hr. remember (fv_lift vo) as fo eqn:Hfo. remember (fv_lift vn) as fnew eqn:Hfn.
    revert l. induction Hr as [m fvo fv'|fs sz al fvs k offset fm fvk o m' fvo fv' fvk' Hk Hfvk Hr IH
      |vars dc sz al t d vm offset tg o m' fvo fv' d' Hvm Hr IH]; intros l; subst.
    - by rewrite !gcells_lift_iff.
    - rewrite !gcells_tuple. apply big_sepL_same_length; [by rewrite length_insert|].
      intros j fvj fvj' Hj Hj'. destruct (decide (j = k)) as [->|Hne].
      + rewrite list_lookup_insert in Hj; [|by eapply lookup_lt_Some]. injection Hj as <-.
        rewrite Hfvk in Hj'. injection Hj' as <-. rewrite Hk. by apply IH.
      + rewrite list_lookup_insert_ne in Hj; [|done]. rewrite Hj in Hj'. by injection Hj' as <-.
    - rewrite !gcells_enum Hvm. by apply IH.
  Qed.

  (** The plain sub-value at [o] of owned contents: its bytes, and the contents with any
      new plain sub-value there. *)
  Lemma gcont_sub_acc l m fv o m' vo :
    mty_wf m → fv_sub m fv o m' (fv_lift vo) →
    gcont l m fv ⊢ ∃ bs, ⌜decode_value m' bs = Some vo⌝ ∗ (l +ₗ o) ↦b bs ∗
      (∀ bs' vn fvn, ⌜decode_value m' bs' = Some vn⌝ -∗
         ⌜fv_repl m fv o m' (fv_lift vo) (fv_lift vn) fvn⌝ -∗ (l +ₗ o) ↦b bs' -∗ gcont l m fvn).
  Proof.
    iIntros (Hwf Hsub) "(%R & %fbs & Hfb & [%Hrep %HR] & Hc)".
    destruct (frepr_sub_plain _ _ _ _ _ _ _ HR Hrep Hsub Hwf (fv_cells_lift vo))
      as (bs & v & Hsl & Hd & Hv). apply fv_lift_inj in Hv. subst v.
    have Hb := fv_sub_bound _ _ _ _ _ Hsub Hwf. have Hl := frepr_length _ _ _ _ HR Hrep.
    rewrite /gfbytes (big_sepL_select (in_rng o (mty_size m'))) big_sepL_rng; [|lia].
    rewrite Hsl big_sepL_fmap. iDestruct "Hfb" as "[Hbs Hrest]".
    iExists bs. iSplit; [done|]. iSplitL "Hbs"; [by rewrite heap_mapsto_bytes_pos_shift|].
    iIntros (bs' vn fvn Hd' Hr) "Hbs'".
    have Hl' := decode_value_length _ _ _ Hd'. have Hlb := decode_value_length _ _ _ Hd.
    iExists R, (list_inserts o (inr <$> bs') fbs). iSplitL "Hbs' Hrest"; [|iSplit].
    - have Hsl' : list_slice o (mty_size m') (list_inserts o (inr <$> bs') fbs) = inr <$> bs'.
      { replace (list_inserts o (inr <$> bs') fbs) with (list_inserts (o + 0) (inr <$> bs') fbs)
          by by rewrite Nat.add_0_r.
        rewrite list_slice_inserts_in; [|lia|rewrite length_fmap; lia].
        rewrite list_inserts_all //. rewrite length_fmap /list_slice length_take length_drop. lia. }
      iEval (rewrite /gfbytes). iApply (big_sepL_select (in_rng o (mty_size m'))).
      iSplitL "Hbs'".
      { iApply (big_sepL_rng with "[Hbs']"); [rewrite length_inserts; lia|].
        rewrite Hsl' big_sepL_fmap. by rewrite heap_mapsto_bytes_pos_shift. }
      iApply (big_sepL_same_length with "Hrest"); [by rewrite length_inserts|].
      intros i fb' fb Hi' Hi. case_decide as Hin; [done|].
      rewrite list_lookup_inserts_Some in Hi'. destruct Hi' as [[_ Hi']|[Hr' _]].
      + rewrite Hi in Hi'. by injection Hi' as <-.
      + exfalso. apply Hin. rewrite length_fmap in Hr'. rewrite /in_rng. lia.
    - iPureIntro. split; [|done]. eapply frepr_upd; [done|done|by eapply fv_repl_upd|done|done].
    - by rewrite (gcells_repl _ _ _ _ _ _ _ _ Hr).
  Qed.

  (** The same, at fixed fancy bytes: the contents are given back at the same bytes. *)
  Lemma gcont_c_sub_view l m fv fbs o m' vo :
    mty_wf m → fv_sub m fv o m' (fv_lift vo) →
    gcont_c m l fv fbs ⊢ ∃ bs, ⌜decode_value m' bs = Some vo⌝ ∗ (l +ₗ o) ↦b bs ∗
      ((l +ₗ o) ↦b bs -∗ gcont_c m l fv fbs).
  Proof.
    iIntros (Hwf Hsub) "(%R & Hfb & [%Hrep %HR] & Hc)".
    destruct (frepr_sub_plain _ _ _ _ _ _ _ HR Hrep Hsub Hwf (fv_cells_lift vo))
      as (bs & v & Hsl & Hd & Hv). apply fv_lift_inj in Hv. subst v.
    have Hb := fv_sub_bound _ _ _ _ _ Hsub Hwf. have Hl := frepr_length _ _ _ _ HR Hrep.
    iEval (rewrite (gfbytes_slice l fbs o (mty_size m')); [|lia]) in "Hfb".
    iEval (rewrite Hsl gfbytes_bytes) in "Hfb".
    iDestruct "Hfb" as "(F1 & Hbs & F2)". iExists bs. iFrame "Hbs". iSplit; [done|].
    iIntros "Hbs". iExists R. iFrame "Hc". iSplit; [|done].
    iEval (rewrite (gfbytes_slice l fbs o (mty_size m')); [|lia]).
    iEval (rewrite Hsl gfbytes_bytes). iFrame.
  Qed.

  Lemma gcont_sub_view l m fv o m' vo :
    mty_wf m → fv_sub m fv o m' (fv_lift vo) →
    gcont l m fv ⊢ ∃ bs, ⌜decode_value m' bs = Some vo⌝ ∗ (l +ₗ o) ↦b bs ∗
      ((l +ₗ o) ↦b bs -∗ gcont l m fv).
  Proof.
    iIntros (Hwf Hsub) "C". iDestruct (gcont_sub_acc with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iApply ("Cl" with "[//] [] Hbs").
    iPureIntro. by apply fv_sub_repl_refl.
  Qed.

End gcells_sub.

(** ** Program steps *)
Section gcells_wp.
  Context `{!typeG Σ}.
  Implicit Types (l : thin_ptr) (m : mty) (fv : FValue).
  Notation gca γ l := (gmb_a (S:=thin_ptr) (T:=FValue) γ l).

  (** *** Moves: typed [Load]/[Store] and verbatim [MemCopy] of a value with cells *)

  (** A typed [Load] moves the cells of the value (and the cells nested in them) out: the
      location keeps plain bytes, and the cells travel with the loaded value. The loaded value
      agrees with [fv] outside its cells ([fv_agree]); its check ([check_value]) is given by
      [Chk]. *)
  Lemma wp_gcont_load_move E l m fv P Q :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m → thin_ptr_aligned l (mty_align m) →
    {{{ gcells_ctx ∗ £ 1 ∗ gcont l m fv ∗ P ∗
        (∀ v, ⌜fv_agree m fv v⌝ -∗ check_upd E m v P (Q v)) }}}
      Load Na1Ord m (MLit $ VPtr l) @ E
    {{{ v bs, RET MLitV v; l ↦b bs ∗ ⌜decode_value m bs = Some v⌝ ∗ gtransit m fv v ∗ Q v }}}.
  Proof.
    iIntros (HE Hwf Hal Φ) "(#GC & Lc & C & P & Chk) HΦ".
    iMod (gcont_open with "GC Lc C") as (bs v) "(Hbs & %Hd & %Hag & Tr)"; [done..|].
    iApply (wp_load_na_chk _ _ _ _ _ P (Q v) with "[$Hbs $P Chk]"); [done|done| |].
    { by iApply "Chk". }
    iIntros "!> [Hbs Q]". iApply "HΦ". by iFrame.
  Qed.

  (** A typed [Store] of a value whose cells are in transit puts them at the new location:
      the bytes there are [encode_value m v], which decode to [v] (re-encoding). *)
  Lemma wp_gtransit_store E l' m fv v bs0 :
    lazyE ∪ ↑naN ⊆ E → mty_wf m → thin_ptr_aligned l' (mty_align m) → length bs0 = mty_size m →
    {{{ ▷ l' ↦b bs0 ∗ gtransit m fv v }}} Store Na1Ord m (MLit $ VPtr l') (MLit v) @ E
    {{{ RET #☠; gcont l' m fv }}}.
  Proof.
    iIntros (HE Hwf Hal Hlen Φ) "[Hbs [[%Hvwf _] [_ Cl]]] HΦ". iApply wp_fupd.
    iApply (wp_store_na with "Hbs"); [set_solver|done|done|done|]. iIntros "!> Hbs".
    iMod (fupd_mask_subseteq lazyE) as "Hclm"; [set_solver|].
    iMod ("Cl" with "[%] Hbs") as "C"; [by apply decode_encode_value|].
    iMod "Hclm" as "_". iApply "HΦ". by iApply gcont_of_c.
  Qed.

  (** The same at the exact contents: the canonical fancy bytes of [fv] with the stored bytes;
      for a value without cells, [v] is its MiniRust value. *)
  Lemma wp_gtransit_store_c E l' m fv v bs0 :
    lazyE ∪ ↑naN ⊆ E → mty_wf m → thin_ptr_aligned l' (mty_align m) → length bs0 = mty_size m →
    {{{ ▷ l' ↦b bs0 ∗ gtransit m fv v }}} Store Na1Ord m (MLit $ VPtr l') (MLit v) @ E
    {{{ RET #☠; gcont_c m l' fv (fb_mix (fv_fbytes m fv) (encode_value m v)) ∗
      ⌜∀ w0, fv = fv_lift w0 → v = w0⌝ }}}.
  Proof.
    iIntros (HE Hwf Hal Hlen Φ) "[Hbs [[%Hvwf %Hl] [_ Cl]]] HΦ". iApply wp_fupd.
    iApply (wp_store_na with "Hbs"); [set_solver|done|done|done|]. iIntros "!> Hbs".
    iMod (fupd_mask_subseteq lazyE) as "Hclm"; [set_solver|].
    iMod ("Cl" with "[%] Hbs") as "C"; [by apply decode_encode_value|].
    iMod "Hclm" as "_". iApply "HΦ". by iFrame.
  Qed.

  (** A typed move: [Store m (Load m)]. *)
  Lemma wp_gcont_move E l l' m fv bs0 :
    lazyE ∪ ↑gcellsN ∪ ↑naN ⊆ E → mty_wf m → thin_ptr_aligned l (mty_align m) →
    thin_ptr_aligned l' (mty_align m) → length bs0 = mty_size m → (∀ σ v, check_value σ m v) →
    {{{ gcells_ctx ∗ £ 1 ∗ gcont l m fv ∗ ▷ l' ↦b bs0 }}}
      Store Na1Ord m (MLit $ VPtr l') (Load Na1Ord m (MLit $ VPtr l)) @ E
    {{{ bs, RET #☠; l ↦b bs ∗ gcont l' m fv }}}.
  Proof.
    iIntros (HE Hwf Hal Hal' Hlen Hc Φ) "(#GC & Lc & C & Hl') HΦ".
    wp_bind (Load _ _ _).
    iApply (wp_gcont_load_move _ _ _ _ True%I (λ _, True%I) with "[$GC $Lc $C]");
      [set_solver|done|done| |].
    { iSplit; [done|]. iIntros (v _). iApply check_upd_pure. intros σ. apply Hc. }
    iIntros "!>" (v bs) "(Hbs & _ & Tr & _)".
    iApply (wp_gtransit_store with "[$Hl' $Tr]"); [set_solver|done|done|done|].
    iIntros "!> C". iApply "HΦ". iFrame.
  Qed.

  (** A verbatim move: [MemCopy]. The bytes at the new location are the old ones. *)
  Lemma wp_gcont_memcopy E l l' m fv bs0 :
    lazyE ∪ ↑gcellsN ∪ ↑naN ⊆ E → mty_wf m → thin_ptr_aligned l (mty_align m) →
    thin_ptr_aligned l' (mty_align m) → length bs0 = mty_size m →
    {{{ gcells_ctx ∗ £ 1 ∗ gcont l m fv ∗ ▷ l' ↦b bs0 }}}
      MemCopy Na1Ord m (MLit $ VPtr l') (MLit $ VPtr l) @ E
    {{{ bs, RET #☠; l ↦b bs ∗ ⌜length bs = mty_size m⌝ ∗ gcont l' m fv }}}.
  Proof.
    iIntros (HE Hwf Hal Hal' Hlen Φ) "(#GC & Lc & C & Hl') HΦ".
    iMod (gcont_open with "GC Lc C") as (bs v) "(Hbs & %Hd & _ & Tr)"; [set_solver|done|].
    iApply wp_fupd.
    iApply (wp_memcopy with "[$Hl' $Hbs]");
      [set_solver|done|done|done|by eapply decode_value_length|].
    iIntros "!> [Hl' Hbs]".
    iMod (gtransit_close with "Tr Hl'") as "C"; [set_solver|done|].
    iModIntro. iApply "HΦ". iFrame. iPureIntro. by eapply decode_value_length.
  Qed.

  (** *** Accesses to plain sub-values of owned contents (e.g. through a lend) *)
  Lemma wp_gcont_load_na_sub E l m fv o m' vo :
    mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ gcont l m fv }}} Load Na1Ord m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; gcont l m fv }}}.
  Proof.
    iIntros (Hwf Hal Hsub Hc Φ) "C HΦ". iDestruct (gcont_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iApply (wp_load_na with "Hbs"); [done|done|done|]. iIntros "!> Hbs". iApply "HΦ". by iApply "Cl".
  Qed.

  Lemma wp_gcont_load_sc_sub E l m fv o m' vo :
    mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ gcont l m fv }}} Load ScOrd m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; gcont l m fv }}}.
  Proof.
    iIntros (Hwf Hal Hsub Hc Φ) "C HΦ". iDestruct (gcont_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iApply (wp_load_sc with "Hbs"); [done|done|done|]. iIntros "!> Hbs". iApply "HΦ". by iApply "Cl".
  Qed.

  Lemma wp_gcont_store_na_sub E l m fv o m' vo vn fvn :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → val_wf m' vn →
    fv_repl m fv o m' (fv_lift vo) (fv_lift vn) fvn →
    {{{ gcont l m fv }}} Store Na1Ord m' (MLit $ VPtr (l +ₗ o)) (MLit vn) @ E
    {{{ RET #☠; gcont l m fvn }}}.
  Proof.
    iIntros (HE Hwf Hal Hvn Hr Φ) "C HΦ". have Hsub := fv_repl_sub _ _ _ _ _ _ _ Hr.
    have Hwf' := fv_sub_wf _ _ _ _ _ Hsub Hwf.
    iDestruct (gcont_sub_acc with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iApply (wp_store_na with "Hbs"); [done|done|done|by eapply decode_value_length|].
    iIntros "!> Hbs". iApply "HΦ". iApply ("Cl" with "[%] [//] Hbs"). by apply decode_encode_value.
  Qed.

  Lemma wp_gcont_store_sc_sub E l m fv o m' vo vn fvn :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → val_wf m' vn →
    fv_repl m fv o m' (fv_lift vo) (fv_lift vn) fvn →
    {{{ gcont l m fv }}} Store ScOrd m' (MLit $ VPtr (l +ₗ o)) (MLit vn) @ E
    {{{ RET #☠; gcont l m fvn }}}.
  Proof.
    iIntros (HE Hwf Hal Hvn Hr Φ) "C HΦ". have Hsub := fv_repl_sub _ _ _ _ _ _ _ Hr.
    have Hwf' := fv_sub_wf _ _ _ _ _ Hsub Hwf.
    iDestruct (gcont_sub_acc with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iApply (wp_store_sc with "Hbs"); [done|done|done|by eapply decode_value_length|].
    iIntros "!> Hbs". iApply "HΦ". iApply ("Cl" with "[%] [//] Hbs"). by apply decode_encode_value.
  Qed.

  (** Compare-and-exchange of a plain sub-value; the check of the current sub-value is given by
      [Chk]. *)
  Lemma wp_gcont_mcas_sub E l m fv o m' vo v1 v2 fvn P Q :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → val_wf m' v2 →
    fv_repl m fv o m' (fv_lift vo) (fv_lift v2) fvn →
    {{{ gcont l m fv ∗ P ∗ check_upd E m' vo P Q }}}
      MCAS m' (MLit $ VPtr (l +ₗ o)) (MLit v1) (MLit v2) @ E
    {{{ b, RET MLitV (VBool b);
        ((⌜b = true ∧ vo = v1⌝ ∗ gcont l m fvn) ∨ (⌜b = false ∧ vo ≠ v1⌝ ∗ gcont l m fv)) ∗ Q }}}.
  Proof.
    iIntros (HE Hwf Hal Hv2 Hr Φ) "(C & P & Chk) HΦ". have Hsub := fv_repl_sub _ _ _ _ _ _ _ Hr.
    have Hwf' := fv_sub_wf _ _ _ _ _ Hsub Hwf.
    iDestruct (gcont_sub_acc with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iApply (wp_mcas_chk _ _ _ _ _ _ _ _ _ P Q with "[$Hbs $P $Chk]"); [done|done|done|done|].
    iIntros "!>" (b) "[[[[-> ->] Hbs]|[[-> %Hne] Hbs]] Q]"; iApply "HΦ"; iFrame "Q".
    - iLeft. iSplit; [done|]. iApply ("Cl" with "[%] [//] Hbs"). by apply decode_encode_value.
    - iRight. iSplit; [done|]. iApply ("Cl" with "[//] [%] Hbs"). by apply fv_sub_repl_refl.
  Qed.

  (** *** Guarded loads of plain sub-values (shared access, through (L2)) *)
  Lemma wp_gcont_load_na_guarded E l m fv o m' vo G d :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ (G &&{↑naN; d}&&> gcont l m fv) ∗ G ∗ £ (2*d) }}}
      Load Na1Ord m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; G }}}.
  Proof.
    iIntros (HE Hwf Hal Hsub Hc Φ) "(#Guard & G & £) HΦ".
    iApply (wp_load_na_guarded_gen _ _ _ _ _ (gcont l m fv) (λ bs, decode_value m' bs = Some vo)
      with "[$Guard $G $£]"); [done|intros ??; exact Hal|by intros ? ->|done| |done].
    iIntros "!> C". iDestruct (gcont_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. by iFrame.
  Qed.

  (** The atomic load of a guarded proposition [P] that contains bytes [bs] with [Ψ bs] (as
      [wp_load_na_guarded_gen]; the guard is opened around the single step); the check of the
      loaded value is given by [Chk]. *)
  Lemma wp_load_sc_guarded_gen_chk E l m v G P (Ψ : list abyte → Prop) d Q :
    ↑naN ⊆ E → (∀ bs, Ψ bs → thin_ptr_aligned l (mty_align m)) →
    (∀ bs, Ψ bs → decode_value m bs = Some v) →
    {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗ G ∗ £ d ∗
        check_upd E m v True Q }}}
      Load ScOrd m (MLit $ VPtr l) @ E
    {{{ RET MLitV v; G ∗ Q }}}.
  Proof.
    iIntros (? Hal HΨ Φ) "(#Guard & #HP & G & £ & Chk) HΦ".
    iApply wp_lift_atomic_base_step_no_fork; auto.
    iIntros (σ1 stepcnt κ κs n') "[Hσ Ht]".
    iMod ("Chk" with "[//] Hσ") as "(%Hc & Hσ & Q)".
    iDestruct "Hσ" as (hF) "(HB & HhF & %REL & ato)".
    iMod (guards_open_later with "Guard G") as "Open"; [done|].
    iMod (lc_fupd_elim_laterN with "£ Open") as ">[P Back]".
    iDestruct ("HP" with "P") as (bs HΨbs) "[Hbs Hcl]".
    have Hdec := HΨ _ HΨbs. have Hlen := decode_value_length _ _ _ Hdec.
    have {}Hal := Hal _ HΨbs.
    iDestruct (bytes_ctx_lookup with "HB Hbs") as %Hrange.
    iMod ("Back" with "[Hbs Hcl]") as "G"; [by iApply "Hcl"|].
    have Hrange' := Hrange.
    iModIntro. iSplit. { iPureIntro. eexists _, _, _, _. by eapply LoadScS. }
    iNext; iIntros (e2 σ2 efs Hstep) "credit"; lrust.lang.tactics.inv_head_step.
    match goal with H : mem_range _ _ _ ?bs' |- _ =>
      have Heq := mem_range_det _ _ _ _ _ _ Hrange' H ltac:(lia) end. subst.
    match goal with H : decode_value _ _ = Some _ |- _ => rewrite Hdec in H; simplify_eq end.
    iMod (time_interp_step with "Ht") as "$". iModIntro. iSplit; [done|].
    iSplitR "HΦ G Q"; [by iFrame|]. iApply "HΦ". by iFrame.
  Qed.

  Lemma wp_load_sc_guarded_gen E l m v G P (Ψ : list abyte → Prop) d :
    ↑naN ⊆ E → (∀ bs, Ψ bs → thin_ptr_aligned l (mty_align m)) →
    (∀ bs, Ψ bs → decode_value m bs = Some v) → (∀ σ, check_value σ m v) →
    {{{ (G &&{↑naN; d}&&> P) ∗ □ (P -∗ ∃ bs, ⌜Ψ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) ∗ G ∗ £ d }}}
      Load ScOrd m (MLit $ VPtr l) @ E
    {{{ RET MLitV v; G }}}.
  Proof.
    iIntros (? Hal HΨ Hc Φ) "(Guard & HP & G & £) HΦ".
    iApply (wp_load_sc_guarded_gen_chk _ _ _ _ _ _ _ _ True%I with "[$Guard $HP $G $£]");
      [done..| |].
    { by iApply check_upd_pure. }
    iIntros "!> [G _]". by iApply "HΦ".
  Qed.

  Lemma wp_gcont_load_sc_guarded E l m fv o m' vo G d :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ (G &&{↑naN; d}&&> gcont l m fv) ∗ G ∗ £ d }}}
      Load ScOrd m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; G }}}.
  Proof.
    iIntros (HE Hwf Hal Hsub Hc Φ) "(#Guard & G & £) HΦ".
    iApply (wp_load_sc_guarded_gen _ _ _ _ _ (gcont l m fv) (λ bs, decode_value m' bs = Some vo)
      with "[$Guard $G $£]"); [done|intros ??; exact Hal|by intros ? ->|done| |done].
    iIntros "!> C". iDestruct (gcont_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. by iFrame.
  Qed.

  (** Shared reads through a cell: guards of its move right and of its permission ((L2)); the
      instance is at the erased type of the contents. *)
  Lemma wp_gcell_load_na_shared E γ l m fv o m' vo G d :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ gmb_inv (gcont_c (mty_erase m)) γ ∗ (G &&{↑naN; d}&&> gca γ l) ∗ (G &&{↑naN; d}&&> gmb_b γ fv) ∗
        G ∗ £ (2*d) }}}
      Load Na1Ord m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; G }}}.
  Proof.
    iIntros (HE Hwf Hal Hsub Hc Φ) "(#GI & #Ga & #Gb & G & £) HΦ".
    iDestruct (gcell_share with "GI Ga Gb") as "Gc".
    { rewrite /naN /NllftUsr2. solve_ndisj. }
    iEval (setoid_rewrite gcont_c_erase) in "Gc".
    iApply (wp_load_na_guarded_gen _ _ _ _ _ (∃ fbs, gcont_c m l fv fbs ∗ gmb_pin γ fbs)
      (λ bs, decode_value m' bs = Some vo) with "[$Gc $G $£]"); [done|intros ??; exact Hal|by intros ? ->|done| |done].
    iIntros "!> (%fbs & C & Pin)".
    iDestruct (gcont_c_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iExists fbs. iFrame "Pin".
    by iApply "Cl".
  Qed.

  Lemma wp_gcell_load_sc_shared E γ l m fv o m' vo G d :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') → fv_sub m fv o m' (fv_lift vo) →
    (∀ σ, check_value σ m' vo) →
    {{{ gmb_inv (gcont_c (mty_erase m)) γ ∗ (G &&{↑naN; d}&&> gca γ l) ∗ (G &&{↑naN; d}&&> gmb_b γ fv) ∗
        G ∗ £ d }}}
      Load ScOrd m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; G }}}.
  Proof.
    iIntros (HE Hwf Hal Hsub Hc Φ) "(#GI & #Ga & #Gb & G & £) HΦ".
    iDestruct (gcell_share with "GI Ga Gb") as "Gc".
    { rewrite /naN /NllftUsr2. solve_ndisj. }
    iEval (setoid_rewrite gcont_c_erase) in "Gc".
    iApply (wp_load_sc_guarded_gen _ _ _ _ _ (∃ fbs, gcont_c m l fv fbs ∗ gmb_pin γ fbs)
      (λ bs, decode_value m' bs = Some vo) with "[$Gc $G $£]"); [done|intros ??; exact Hal|by intros ? ->|done| |done].
    iIntros "!> (%fbs & C & Pin)".
    iDestruct (gcont_c_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iExists fbs. iFrame "Pin".
    by iApply "Cl".
  Qed.
  (** The same, at the placement [gcell_thin_ptr m l] of the instance (for a zero-sized cell,
      [gcell_zloc]): the contents are read at the location [l] of the cell. *)
  Lemma wp_gcell_load_sc_shared_thin_ptr E γ l m fv o m' vo G d Q :
    ↑naN ⊆ E → mty_wf m → thin_ptr_aligned (l +ₗ Z.of_nat o) (mty_align m') →
    fv_sub m fv o m' (fv_lift vo) →
    {{{ gmb_inv (gcont_c (mty_erase m)) γ ∗ (G &&{↑naN; d}&&> gca γ (gcell_thin_ptr m l)) ∗
        (G &&{↑naN; d}&&> gmb_b γ fv) ∗ G ∗ £ d ∗ check_upd E m' vo True Q }}}
      Load ScOrd m' (MLit $ VPtr (l +ₗ o)) @ E
    {{{ RET MLitV vo; G ∗ Q }}}.
  Proof.
    iIntros (HE Hwf Hal Hsub Φ) "(#GI & #Ga & #Gb & G & £ & Chk) HΦ".
    iDestruct (gcell_share with "GI Ga Gb") as "Gc".
    { rewrite /naN /NllftUsr2. solve_ndisj. }
    iEval (setoid_rewrite gcont_c_erase) in "Gc".
    iApply (wp_load_sc_guarded_gen_chk _ _ _ _ _ (∃ fbs, gcont_c m (gcell_thin_ptr m l) fv fbs ∗ gmb_pin γ fbs)
      (λ bs, decode_value m' bs = Some vo) with "[$Gc $G $£ $Chk]"); [done|intros ??; exact Hal|by intros ? ->| |done].
    iIntros "!> (%fbs & C & Pin)". rewrite gcont_c_thin_ptr.
    iDestruct (gcont_c_sub_view with "C") as (bs Hd) "[Hbs Cl]"; [done..|].
    iExists bs. iFrame "Hbs". iSplit; [done|]. iIntros "Hbs". iExists fbs. iFrame "Pin".
    rewrite gcont_c_thin_ptr. by iApply "Cl".
  Qed.
End gcells_wp.

