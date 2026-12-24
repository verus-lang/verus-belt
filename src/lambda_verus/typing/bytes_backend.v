From lrust.typing Require Export own.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Byte backends

A byte backend says who owns the fancy bytes of a byte region: the backend [[]] owns the
points-to [l ↦b [b]] of a plain byte ([gfb]; a label is owned by nobody); the backend
[γ :: bk] owns the reference [vc_ref γ l fb] of the counting instance [γ], with the
allocation witness [thin_ptr_in_alloc l] ([bkb_in_alloc]: at every backend, a byte gives it),
([guarding/lib/vcounting.v]) of any fancy byte, label or plain, whose counters store the fancy
bytes at the backend [bk] ([bkb bk]). An unfolded union node is such an instance: it holds the counters
of the bytes of the union, and its fields own the references
(see [design_docs/union-counting.md] §2).

- [bkb bk l fb] (also written [bkfb]), [bkfbytes bk l fbs], [bkbytes bk l bs]: the bytes at a
  backend (at [[]], [bkfbytes [] l fbs] is [gfbytes l fbs] and [bkbytes [] l bs] is
  [l ↦b bs]).
- [bk_wf bk]: the storages of the instances of [bk] (persistent).
- [bytes_frz_b bk ty l x fbs]: [bytes_frz ty l x fbs] with the plain bytes at [bk]; the move
  rights of the cells ([gcells]) are owned directly at any backend.
- [bkfbytes_guard]: the plain bytes at any backend guard the plain bytes at [[]], with no
  later (each level is the batched guard [vc_refs_guard] of its instance, whose stored bytes
  are timeless).
- [bk_alloc], [bkfbytes_exchange], [bkfbytes_return]: the instance of a region, with an empty
  counter per byte; the exchange of the counters at count 1 and the references of a range for
  the bytes at the backend below, and back.
- [bkslots γ l fbs f]: the node's part of a region, one slot per byte ([f i = None]: the
  byte is owned elsewhere; [f i = Some n]: it is stored, with [n] references out); the laws of a
  range ([in_range]): [bkslots_issue] (issue and retire references), [bkslots_exchange],
  [bkslots_return] (at new bytes), [bkslots_deposit], [bkslots_withdraw], [bkslots_agree]. *)

Definition bkend := list gname.

(** The namespace of the instances of the byte backends (inside the namespace of the
    guards of the lifetime logic, so that a lifetime guard and a backend guard compose at the
    mask [↑NllftG]). *)
Definition bkN : namespace := NllftG .@ "bkend".

(** Fancy bytes, as a list of locations and bytes. *)
Fixpoint fbs_kvs (l: thin_ptr) (fbs: list fbyte) : list (thin_ptr * fbyte) :=
  match fbs with
  | [] => []
  | fb :: fbs => (l, fb) :: fbs_kvs (l +ₗ 1) fbs
  end.

Lemma fbs_kvs_keys l fbs k :
  k ∈ (fbs_kvs l fbs).*1 → ∃ i : nat, k = l +ₗ i ∧ i < length fbs.
Proof.
  revert l. induction fbs as [|fb fbs IH]=> l /=.
  - by intros ?%elem_of_nil.
  - intros [->|(i & -> & ?)%IH]%elem_of_cons.
    + exists 0. split; [by rewrite shift_thin_ptr_0|lia].
    + exists (S i). split; [by rewrite shift_thin_ptr_S|lia].
Qed.

Lemma fbs_kvs_nodup l fbs : NoDup (fbs_kvs l fbs).*1.
Proof.
  revert l. induction fbs as [|fb fbs IH]=> l /=; [constructor|].
  constructor; [|done]. intros (i & Heq & _)%fbs_kvs_keys.
  rewrite -shift_thin_ptr_S -{1}(shift_thin_ptr_0 l) in Heq. apply shift_thin_ptr_inj in Heq. lia.
Qed.

Section bytes_backend.
  Context `{!typeG Σ}.
  Implicit Types (bk: bkend) (l: thin_ptr) (fbs: list fbyte).

  Definition bkb bk l (fb: fbyte) : iProp Σ :=
    match bk with [] => gfb l fb | γ :: _ => vc_ref γ l fb ∗ thin_ptr_in_alloc l end.
  Fixpoint bk_wf bk : iProp Σ :=
    match bk with
    | [] => True
    | γ :: bk' => ⌜γ ∈ (↑bkN : coPset)⌝ ∗ vc_sto γ (bkb bk') ∗ bk_wf bk'
    end.
  Notation bkfb := bkb (only parsing).
  Definition bkfbytes bk l fbs : iProp Σ := [∗ list] i ↦ fb ∈ fbs, bkfb bk (l +ₗ i) fb.

  (** Plain bytes at a backend (at [[]], the points-to [l ↦b bs], [bkbytes_nil]). *)
  Definition bkbytes bk l (bs: list abyte) : iProp Σ := bkfbytes bk l (inr <$> bs).

  (** The frozen bytes at a backend. *)
  Definition bytes_frz_b {𝔄} bk (ty: type 𝔄) l (x: ~~𝔄) fbs : iProp Σ :=
    ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗
    ∃ R fv, bkfbytes bk l fbs ∗ ⌜ty_fbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗
      gcells l (ty_mty ty) fv.

  Global Instance bkb_timeless bk l fb : Timeless (bkb bk l fb).
  Proof. destruct bk, fb; apply _. Qed.
  Global Instance bkfbytes_timeless bk l fbs : Timeless (bkfbytes bk l fbs).
  Proof. apply _. Qed.
  Global Instance bkbytes_timeless bk l bs : Timeless (bkbytes bk l bs).
  Proof. apply _. Qed.
  Global Instance bytes_frz_b_timeless {𝔄} bk (ty: type 𝔄) l x fbs :
    Timeless (bytes_frz_b bk ty l x fbs).
  Proof. apply _. Qed.
  Global Instance bk_wf_persistent bk : Persistent (bk_wf bk).
  Proof. induction bk; simpl; apply _. Qed.

  (** ** The backend [[]] *)

  Lemma bkfbytes_nil l fbs : bkfbytes [] l fbs ⊣⊢ gfbytes l fbs.
  Proof. apply big_sepL_proper=> i [?|?] _; done. Qed.

  Lemma bkbytes_nil l bs : bkbytes [] l bs ⊣⊢ l ↦b bs.
  Proof. by rewrite /bkbytes bkfbytes_nil gfbytes_bytes. Qed.

  Lemma bytes_frz_b_nil {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz_b [] ty l x fbs ⊣⊢ bytes_frz ty l x fbs.
  Proof. rewrite /bytes_frz_b /bytes_frz. by setoid_rewrite bkfbytes_nil. Qed.

  (** ** Structural lemmas *)

  Lemma bkfbytes_cons bk l fb fbs :
    bkfbytes bk l (fb :: fbs) ⊣⊢ bkfb bk l fb ∗ bkfbytes bk (l +ₗ 1) fbs.
  Proof.
    rewrite /bkfbytes big_sepL_cons shift_thin_ptr_0. f_equiv.
    apply big_sepL_proper=> i ? _. by rewrite shift_thin_ptr_S.
  Qed.

  Lemma bkfbytes_app bk l fbs1 fbs2 :
    bkfbytes bk l (fbs1 ++ fbs2) ⊣⊢ bkfbytes bk l fbs1 ∗ bkfbytes bk (l +ₗ length fbs1) fbs2.
  Proof.
    rewrite /bkfbytes big_sepL_app. f_equiv. apply big_sepL_proper=> j fb _.
    by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  Lemma bkbytes_app bk l bs1 bs2 :
    bkbytes bk l (bs1 ++ bs2) ⊣⊢ bkbytes bk l bs1 ∗ bkbytes bk (l +ₗ length bs1) bs2.
  Proof. by rewrite /bkbytes fmap_app bkfbytes_app length_fmap. Qed.

  Lemma bkfbytes_kvs bk l fbs :
    bkfbytes bk l fbs ⊣⊢ [∗ list] kv ∈ fbs_kvs l fbs, bkb bk kv.1 kv.2.
  Proof.
    revert l. induction fbs as [|fb fbs IH]=> l.
    - by rewrite /bkfbytes.
    - rewrite bkfbytes_cons IH. cbn [fbs_kvs]. by rewrite big_sepL_cons.
  Qed.

  Lemma bkb_in_alloc bk l fb : bkb bk l fb ⊢ bkb bk l fb ∗ thin_ptr_in_alloc l.
  Proof. destruct bk; simpl; [apply gfb_in_alloc|]. iIntros "[R #W]". iFrame "R W". Qed.

  Lemma bkfbytes_in_alloc bk l fbs :
    fbs ≠ [] → bkfbytes bk l fbs ⊢ bkfbytes bk l fbs ∗ thin_ptr_in_alloc l.
  Proof.
    destruct fbs as [|fb fbs]; [done|]. intros _. rewrite bkfbytes_cons.
    iIntros "[B $]". by iApply bkb_in_alloc.
  Qed.

  Lemma bytes_frz_b_length {𝔄} bk (ty: type 𝔄) l x fbs :
    bytes_frz_b bk ty l x fbs -∗ ⌜length fbs = syn_bsize 𝔄⌝.
  Proof. iIntros "[_ (%R & %fv & _ & ([%Hl _] & _) & _)]". by rewrite -(ty_bsize_eq ty). Qed.

  Lemma bytes_frz_b_aligned {𝔄} bk (ty: type 𝔄) l x fbs :
    bytes_frz_b bk ty l x fbs -∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof. by iIntros "[$ _]". Qed.

  (** ** Frozen bytes without their plain bytes

      [bytes_frz_g ty l x fbs] is [bytes_frz ty l x fbs] without the ownership of the plain
      bytes: the value facts and the move rights of the cells. The plain bytes are owned apart,
      at any backend ([bytes_frz_b_g]), or byte by byte at two backends ([bkfbytes_x]). *)
  Definition bytes_frz_g {𝔄} (ty: type 𝔄) l (x: ~~𝔄) fbs : iProp Σ :=
    ⌜thin_ptr_aligned l (ty_align ty)⌝ ∗
    ∃ R fv, ⌜ty_fbytes R ty x fbs ∧ reg_wf R ∧ ty.(ty_fval) x = Some fv⌝ ∗
      gcells l (ty_mty ty) fv.

  Definition fbytes_g_at {𝔄} (ty: type 𝔄) l (fv: FValue) fbs : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ bytes_frz_g ty l x fbs.

  Global Instance bytes_frz_g_timeless {𝔄} (ty: type 𝔄) l x fbs :
    Timeless (bytes_frz_g ty l x fbs).
  Proof. apply _. Qed.
  Global Instance fbytes_g_at_timeless {𝔄} (ty: type 𝔄) l fv fbs :
    Timeless (fbytes_g_at ty l fv fbs).
  Proof. apply _. Qed.

  Lemma bytes_frz_b_g {𝔄} bk (ty: type 𝔄) l x fbs :
    bytes_frz_b bk ty l x fbs ⊣⊢ bkfbytes bk l fbs ∗ bytes_frz_g ty l x fbs.
  Proof.
    rewrite /bytes_frz_b /bytes_frz_g. iSplit.
    - iIntros "[$ (%R & %fv & $ & H)]". iExists R, fv. done.
    - iIntros "[B [$ (%R & %fv & H)]]". iExists R, fv. iFrame.
  Qed.

  Lemma bytes_frz_g_split {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz ty l x fbs ⊣⊢ gfbytes l fbs ∗ bytes_frz_g ty l x fbs.
  Proof. by rewrite -bytes_frz_b_nil bytes_frz_b_g bkfbytes_nil. Qed.

  Lemma bytes_frz_g_length {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz_g ty l x fbs -∗ ⌜length fbs = syn_bsize 𝔄⌝.
  Proof. iIntros "[_ (%R & %fv & ([%Hl _] & _) & _)]". by rewrite -(ty_bsize_eq ty). Qed.

  Lemma bytes_frz_g_aligned {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz_g ty l x fbs -∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof. by iIntros "[$ _]". Qed.

  Lemma bytes_frz_g_fval {𝔄} (ty: type 𝔄) l x fbs :
    bytes_frz_g ty l x fbs -∗ ⌜∃ fv, ty.(ty_fval) x = Some fv⌝.
  Proof. iIntros "[_ (%R & %fv & (_ & _ & %Hfv) & _)]". by iExists fv. Qed.

  Lemma bytes_frz_g_same {𝔄} (ty ty': type 𝔄) l x fbs :
    bytes_frz_g ty l x fbs ⊣⊢ bytes_frz_g ty' l x fbs.
  Proof.
    rewrite /bytes_frz_g /ty_fbytes /ty_bsize /ty_align (ty_mty_same ty ty') (ty_fval_same ty ty').
    done.
  Qed.

  (** The frozen bytes of a value with a MiniRust value, without their bytes: pure. *)
  Lemma bytes_frz_g_plain {𝔄} (ty: type 𝔄) l x v fbs :
    ty.(ty_val) x = Some v →
    bytes_frz_g ty l x fbs ⊣⊢
      ⌜fbs = inr <$> (fb_erase <$> fbs) ∧ ty_bytes ty x (fb_erase <$> fbs) ∧
        thin_ptr_aligned l (ty_align ty)⌝.
  Proof.
    intros Hv. have Hfv := ty_fval_val' _ _ _ Hv. rewrite /bytes_frz_g. iSplit.
    - iIntros "[%Hal (%R & %fv & ((_ & %fv' & %Hfv' & %Hrep) & %HR & _) & _)]".
      rewrite Hfv in Hfv'. injection Hfv' as <-.
      destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & Hd). rewrite fb_erase_plain.
      iPureIntro. split; [done|]. split; [by exists v|done].
    - iIntros "(%Hfbs & (%v' & %Hv' & %Hd) & %Hal)". rewrite Hv in Hv'. injection Hv' as <-.
      iSplit; [done|]. iExists ∅, (fv_lift v).
      iSplit; [|iApply gcells_lift]. iPureIntro. split_and!; [|by intros ???|done]. split.
      + rewrite /ty_bsize -(decode_value_length _ _ _ Hd) -(length_fmap fb_erase fbs). done.
      + exists (fv_lift v). split; [done|]. rewrite Hfbs. by constructor.
  Qed.

  Lemma bytes_frz_g_fval_eq {𝔄} (ty: type 𝔄) l x x' fbs :
    syn_fval x = syn_fval x' → bytes_frz_g ty l x fbs ⊣⊢ bytes_frz_g ty l x' fbs.
  Proof.
    intros H. rewrite /bytes_frz_g /ty_fbytes -!(ty_fval_eq ty x) -!(ty_fval_eq ty x') H. done.
  Qed.

  (** The bytes of a value of a type without cells are plain. *)
  Lemma bytes_frz_g_nocell_plain {𝔄} (ty: type 𝔄) l x fbs :
    syn_nocell 𝔄 → bytes_frz_g ty l x fbs -∗ ⌜Forall is_plain fbs⌝.
  Proof.
    iIntros (Hn) "[_ (%R & %fv & ((_ & %fv' & %Hfv' & %Hrep) & _ & %Hfv) & _)]".
    rewrite -ty_fval_eq syn_fval_nocell // in Hfv'.
    apply fmap_Some_1 in Hfv' as (v & _ & ->). destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & _).
    iPureIntro. apply Forall_fmap, Forall_true. intros b. by exists b.
  Qed.

  (** ** Bytes in memory or at a backend

      [bkfbytes_x bk l fbs]: each byte is owned in memory or at the backend [bk] (the bytes
      of a place at the backend [bk] whose exclusive leaves own their bytes in memory). *)
  Definition bkfbx bk l (fb: fbyte) : iProp Σ := bkfb [] l fb ∨ bkfb bk l fb.
  Definition bkfbytes_x bk l fbs : iProp Σ := [∗ list] i ↦ fb ∈ fbs, bkfbx bk (l +ₗ i) fb.

  Global Instance bkfbx_timeless bk l fb : Timeless (bkfbx bk l fb).
  Proof. apply _. Qed.
  Global Instance bkfbytes_x_timeless bk l fbs : Timeless (bkfbytes_x bk l fbs).
  Proof. apply _. Qed.

  Lemma bkfbx_nil l fb : bkfbx [] l fb ⊣⊢ bkfb [] l fb.
  Proof. rewrite /bkfbx. iSplit; [by iIntros "[$|$]"|iIntros "$"]. Qed.

  Lemma bkfbytes_x_nil l fbs : bkfbytes_x [] l fbs ⊣⊢ gfbytes l fbs.
  Proof. rewrite -bkfbytes_nil. apply big_sepL_proper=> i fb _. apply bkfbx_nil. Qed.

  Lemma bkfbytes_x_mem bk l fbs : gfbytes l fbs ⊢ bkfbytes_x bk l fbs.
  Proof.
    rewrite -bkfbytes_nil. apply big_sepL_mono=> i fb _. iIntros "H". by iLeft.
  Qed.

  Lemma bkfbytes_x_b bk l fbs : bkfbytes bk l fbs ⊢ bkfbytes_x bk l fbs.
  Proof. apply big_sepL_mono=> i fb _. iIntros "H". by iRight. Qed.

  Lemma bkfbytes_x_app bk l fbs1 fbs2 :
    bkfbytes_x bk l (fbs1 ++ fbs2) ⊣⊢ bkfbytes_x bk l fbs1 ∗
      bkfbytes_x bk (l +ₗ length fbs1) fbs2.
  Proof.
    rewrite /bkfbytes_x big_sepL_app. f_equiv. apply big_sepL_proper=> j fb _.
    by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  Lemma bkfbytes_x_concat bk l (sz: nat) (fbss: list (list fbyte)) :
    Forall (λ fbs, length fbs = sz) fbss →
    bkfbytes_x bk l (concat fbss) ⊣⊢
      [∗ list] j ↦ fbs ∈ fbss, bkfbytes_x bk (l +ₗ (j * sz)%nat) fbs.
  Proof.
    revert l. induction fbss as [|fbs fbss IH]=> l Hf; [done|].
    apply Forall_cons in Hf as [Hl Hf]. rewrite (concat_cons fbs fbss) bkfbytes_x_app IH //.
    rewrite big_sepL_cons Nat.mul_0_l shift_thin_ptr_0 Hl. f_equiv. apply big_sepL_proper=> j fb _.
    by rewrite shift_thin_ptr_assoc_nat Nat.mul_succ_l (Nat.add_comm (j * sz)).
  Qed.

  Local Lemma big_sepL_point {A} (l: list A) o (P: iProp Σ) :
    (o < length l)%nat →
    ([∗ list] k ↦ _ ∈ l, if decide (k = o) then P else emp) ⊣⊢ P.
  Proof.
    intros Ho. destruct (lookup_lt_is_Some_2 l o Ho) as [x Hx].
    rewrite (big_sepL_delete _ l o x) // decide_True // .
    rewrite (big_sepL_proper _ (λ _ _, emp%I)); [by rewrite big_sepL_emp right_id|].
    intros k y _. by repeat case_decide.
  Qed.

  (** The bytes [fb] at [l +ₗ o], byte by byte over the positions of a list [fbs] that
      covers them. *)
  Lemma bkfbytes_x_spread {A} bk l o fb (fbs: list A) :
    (o + length fb ≤ length fbs)%nat →
    bkfbytes_x bk (l +ₗ o) fb ⊣⊢
      [∗ list] k ↦ _ ∈ fbs, from_option (bkfbx bk (l +ₗ k)) emp
        (if decide (o ≤ k)%nat then fb !! (k - o)%nat else None).
  Proof.
    induction fb as [|c fb IH] in o |- *; intros Hl.
    - rewrite /bkfbytes_x /=. rewrite (big_sepL_proper _ (λ _ _, emp%I)); [by rewrite big_sepL_emp|].
      intros k _ _. by case_decide.
    - simpl in Hl. rewrite /bkfbytes_x big_sepL_cons shift_thin_ptr_0.
      have -> : ([∗ list] i ↦ c' ∈ fb, bkfbx bk ((l +ₗ o) +ₗ S i) c') ⊣⊢ bkfbytes_x bk (l +ₗ S o) fb.
      { rewrite /bkfbytes_x. apply big_sepL_proper=> i c' _.
        rewrite !shift_thin_ptr_assoc_nat. by rewrite Nat.add_succ_r. }
      rewrite IH; [|lia]. rewrite -(big_sepL_point fbs o (bkfbx bk (l +ₗ o) c)); [|lia].
      rewrite -big_sepL_sep. apply big_sepL_proper=> k _ _.
      repeat case_decide; try lia; subst; rewrite ?Nat.sub_diag /= ?left_id ?right_id //.
      replace (k - o)%nat with (S (k - S o)) by lia. done.
  Qed.

  (** ** Guards *)

  (** One level: the references of the plain bytes guard the plain bytes at the backend
      below. *)
  Lemma bkfbytes_guard_step γ bk l fbs :
    vc_sto γ (bkb bk) ⊢ bkfbytes (γ :: bk) l fbs &&{ {[γ]} }&&> bkfbytes bk l fbs.
  Proof.
    rewrite !bkfbytes_kvs. iIntros "#S". iApply guards_remove_later_rhs. cbn [bkb].
    rewrite big_sepL_sep. iApply guards_weaken_lhs_sep_l.
    iApply (vc_refs_guard with "S"). apply fbs_kvs_nodup.
  Qed.

  (** The plain bytes at any backend guard the plain bytes, with no later. *)
  Lemma bkfbytes_guard E bk l fbs :
    ↑bkN ⊆ E → bk_wf bk ⊢ bkfbytes bk l fbs &&{E}&&> gfbytes l fbs.
  Proof.
    intros HE. induction bk as [|γ bk IH]; simpl.
    - rewrite bkfbytes_nil. iIntros "_". iApply guards_refl.
    - iIntros "(%Hγ & #S & #W)".
      iApply (guards_transitive _ _ (bkfbytes bk l fbs) with "[] []"); [|by iApply IH].
      iApply (guards_weaken_mask {[γ]}); [set_solver|]. by iApply bkfbytes_guard_step.
  Qed.

  (** ** The counters of a region *)

  (** The counter of a byte. *)
  Definition bkcnt γ l (fb: fbyte) (n: nat) : iProp Σ := vc_counter γ l fb n.
  (** The empty counters of a range of [n] bytes. *)
  Definition bkempties γ l (n: nat) : iProp Σ :=
    [∗ list] i ∈ seq 0 n, vc_empty γ (l +ₗ Z.of_nat i).

  Local Lemma big_sepL_seq_len {A} (Φ: nat → iProp Σ) (xs: list A) (j: nat) :
    ([∗ list] i ∈ seq j (length xs), Φ i) ⊣⊢ [∗ list] i ↦ _ ∈ xs, Φ (j + i)%nat.
  Proof.
    revert j. induction xs as [|x xs IH]=> j; [done|].
    rewrite (_ : length (x :: xs) = S (length xs)) // (_ : seq j (S (length xs)) =
      j :: seq (S j) (length xs)) // !big_sepL_cons IH Nat.add_0_r. f_equiv.
    apply big_sepL_proper=> i ? _. by rewrite Nat.add_succ_r.
  Qed.

  Lemma bkempties_list γ l fbs :
    bkempties γ l (length fbs) ⊣⊢ [∗ list] i ↦ _ ∈ fbs, vc_empty γ (l +ₗ i).
  Proof. by rewrite /bkempties big_sepL_seq_len. Qed.

  (** A new instance for a region of [n] bytes, storing bytes at the backend [bk]. *)
  Lemma bk_alloc E bk l (n: nat) :
    ⊢ |={E}=> ∃ γ, ⌜γ ∈ (↑bkN : coPset)⌝ ∗ vc_sto γ (bkb bk) ∗ bkempties γ l n.
  Proof.
    iMod (vc_alloc (bkb bk) E bkN ((λ i : nat, l +ₗ i) <$> seq 0 n)) as (γ) "(% & S & O)".
    { apply NoDup_fmap_2_strong; [|apply NoDup_seq]. intros i j _ _ Heq.
      apply shift_thin_ptr_inj in Heq. lia. }
    iModIntro. iExists γ. iFrame "S". iSplit; [done|]. by rewrite big_sepL_fmap.
  Qed.

  (** ** The slots of a region

      The node of a region holds, per byte, a slot: [None] for a byte owned elsewhere (an
      exclusive byte: the empty counter), [Some n] for a byte stored in the instance, whose
      counter has [n] references out, with the allocation witness of the byte. *)
  Definition bkslot γ l (fb: fbyte) (on: option nat) : iProp Σ :=
    match on with None => vc_empty γ l | Some n => bkcnt γ l fb n ∗ thin_ptr_in_alloc l end.
  Definition bkslots γ l fbs (f: nat → option nat) : iProp Σ :=
    [∗ list] i ↦ fb ∈ fbs, bkslot γ (l +ₗ i) fb (f i).

  Global Instance bkslot_timeless γ l fb on : Timeless (bkslot γ l fb on).
  Proof. destruct on, fb; apply _. Qed.
  Global Instance bkslots_timeless γ l fbs f : Timeless (bkslots γ l fbs f).
  Proof. apply _. Qed.

  Lemma bkslots_ext γ l fbs f f' :
    (∀ i, i < length fbs → f i = f' i) → bkslots γ l fbs f ⊣⊢ bkslots γ l fbs f'.
  Proof.
    intros Hf. apply big_sepL_proper=> i fb Hi. rewrite Hf //. by eapply lookup_lt_Some.
  Qed.

  Lemma bkslots_none γ l fbs : bkslots γ l fbs (λ _, None) ⊣⊢ bkempties γ l (length fbs).
  Proof. by rewrite bkempties_list. Qed.

  (** A slot does not depend on the byte when it is [None]. *)
  Lemma bkslots_none_bytes γ l fbs fbs' f :
    length fbs = length fbs' → (∀ i, fbs !! i ≠ fbs' !! i → f i = None) →
    bkslots γ l fbs f ⊣⊢ bkslots γ l fbs' f.
  Proof.
    revert l f fbs'. induction fbs as [|fb fbs IH]=> l f [|fb' fbs'] //= Hlen Hd.
    rewrite /bkslots !big_sepL_cons. f_equiv.
    - destruct (decide (fb = fb')) as [->|Hne]; [reflexivity|].
      rewrite /bkslot (Hd 0); [reflexivity|]. intros [= ?]. by apply Hne.
    - setoid_rewrite shift_thin_ptr_S. rewrite /bkslots in IH.
      apply (IH (l +ₗ 1) (λ i, f (S i))); [lia|]. intros i. apply (Hd (S i)).
  Qed.

  (** The bytes of a range: the bytes of the slice [list_slice o n fbs] at [l +ₗ o]. *)
  Definition in_range (o n i: nat) : bool := bool_decide (o ≤ i < o + n).

  Lemma bkfbytes_range bk l fbs (o n: nat) :
    (o + n ≤ length fbs)%nat →
    bkfbytes bk (l +ₗ o) (list_slice o n fbs) ⊣⊢
      [∗ list] i ↦ fb ∈ fbs, if in_range o n i then bkfb bk (l +ₗ i) fb else True.
  Proof.
    intros Hle. rewrite /list_slice.
    rewrite -{2}(take_drop o fbs) -{2}(take_drop n (drop o fbs)) !big_sepL_app.
    have Ho: length (take o fbs) = o by rewrite length_take; lia.
    have Hn: length (take n (drop o fbs)) = n by rewrite length_take length_drop; lia.
    rewrite Ho Hn.
    rewrite (big_sepL_proper _ (λ _ _, emp%I) (take o fbs)); last first.
    { intros i fb Hi%lookup_lt_Some. rewrite Ho in Hi.
      rewrite /in_range bool_decide_false; [|lia]. iSplit; by iIntros. }
    rewrite (big_sepL_proper (λ k y, if in_range o n (o + (n + k)) then
      bkfb bk (l +ₗ (o + (n + k))%nat) y else True)%I (λ _ _, emp%I)); last first.
    { intros i fb _. rewrite /in_range bool_decide_false; [|lia]. iSplit; by iIntros. }
    rewrite !big_sepL_emp left_id right_id /bkfbytes. apply big_sepL_proper=> i fb Hi.
    have Hi' := lookup_lt_Some _ _ _ Hi. rewrite Hn in Hi'.
    rewrite /in_range bool_decide_true; [|lia]. by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  (** Issue (and retire) the references of a range whose bytes are stored. *)
  Lemma bkslots_issue γ bk l fbs f (o n: nat) :
    (o + n ≤ length fbs)%nat → (∀ i, o ≤ i < o + n → is_Some (f i)) →
    bkslots γ l fbs f ⊣⊢
      bkslots γ l fbs (λ i, if in_range o n i then S <$> f i else f i) ∗
      bkfbytes (γ :: bk) (l +ₗ o) (list_slice o n fbs).
  Proof.
    intros Hle Hs. rewrite bkfbytes_range // /bkslots -big_sepL_sep.
    apply big_sepL_proper=> i fb _. rewrite /in_range. case_bool_decide as Hi; [|by rewrite right_id].
    destruct (Hs i Hi) as [k ->]. simpl. rewrite /bkcnt vc_issue.
    iSplit; [iIntros "[[C R] #W]"; iFrame "C R W"|iIntros "[[C W] [R _]]"; iFrame].
  Qed.

  (** Exchange the stored bytes of a range at count 1 and their references for the bytes at
      the backend below. *)
  Lemma bkslots_exchange γ bk l fbs f (o n: nat) :
    (o + n ≤ length fbs)%nat → (∀ i, o ≤ i < o + n → f i = Some 1) →
    vc_sto γ (bkb bk) ⊢
      bkslots γ l fbs f ∗ bkfbytes (γ :: bk) (l +ₗ o) (list_slice o n fbs) ={{[γ]}}=∗
      bkslots γ l fbs (λ i, if in_range o n i then None else f i) ∗
      bkfbytes bk (l +ₗ o) (list_slice o n fbs).
  Proof.
    iIntros (Hle Hs) "#S [C B]". rewrite !bkfbytes_range // /bkslots.
    iCombine "C B" as "CB". rewrite -!big_sepL_sep. iApply big_sepL_fupd.
    iApply (big_sepL_impl with "CB"). iIntros "!>" (i fb _) "[C B]". rewrite /in_range.
    case_bool_decide as Hi; [|by iFrame]. rewrite (Hs i Hi) /=.
    iDestruct "C" as "[C _]". iDestruct "B" as "[B _]".
    iMod (vc_exchange with "S [$C $B]") as "[$ >$]". done.
  Qed.

  (** Return the bytes of a range at the backend below (any bytes [fbs'] of the length of
      the range): their slots store them at count 1, with their references. *)
  Lemma bkslots_return γ bk l fbs fbs' f (o: nat) :
    (o + length fbs' ≤ length fbs)%nat → (∀ i, o ≤ i < o + length fbs' → f i = None) →
    vc_sto γ (bkb bk) ⊢ bkslots γ l fbs f ∗ bkfbytes bk (l +ₗ o) fbs' ={{[γ]}}=∗
      bkslots γ l (take o fbs ++ fbs' ++ drop (o + length fbs') fbs)
        (λ i, if in_range o (length fbs') i then Some 1 else f i) ∗
      bkfbytes (γ :: bk) (l +ₗ o) fbs'.
  Proof.
    iIntros (Hle Hs) "#S [C B]". set fbs2 := take o fbs ++ fbs' ++ drop (o + length fbs') fbs.
    have Hl2 : length fbs2 = length fbs.
    { rewrite /fbs2 !length_app length_take length_drop. lia. }
    have Hsl : list_slice o (length fbs') fbs2 = fbs'.
    { rewrite /fbs2 /list_slice drop_app_ge length_take; [|lia].
      rewrite (_ : o - o `min` length fbs = 0); [|lia]. by rewrite drop_0 take_app_length. }
    rewrite (bkslots_none_bytes γ l fbs fbs2); [|done|]; last first.
    { intros i Hne. apply Hs. split.
      - destruct (decide (o ≤ i)); [done|]. contradict Hne.
        rewrite /fbs2 lookup_app_l ?length_take; [|lia]. rewrite lookup_take //; lia.
      - destruct (decide (i < o + length fbs')); [done|]. contradict Hne.
        rewrite /fbs2 lookup_app_r ?length_take; [|lia]. rewrite lookup_app_r; [|lia].
        rewrite lookup_drop. f_equal. lia. }
    rewrite -{1 3}Hsl !bkfbytes_range ?Hl2 // /bkslots.
    iCombine "C B" as "CB". rewrite -!big_sepL_sep. iApply big_sepL_fupd.
    iApply (big_sepL_impl with "CB"). iIntros "!>" (i fb _) "[C B]". rewrite /in_range.
    case_bool_decide as Hi; [|by iFrame]. rewrite (Hs i Hi) /=.
    iDestruct (bkb_in_alloc with "B") as "[B #W]".
    iMod (vc_return with "S [$C $B]") as "[$ $]". by iFrame "W".
  Qed.

  (** Deposit (and withdraw) the bytes of a range at count 0. *)
  Lemma bkslots_deposit γ bk l fbs f (o n: nat) :
    (o + n ≤ length fbs)%nat → (∀ i, o ≤ i < o + n → f i = None) →
    vc_sto γ (bkb bk) ⊢ bkslots γ l fbs f ∗ bkfbytes bk (l +ₗ o) (list_slice o n fbs)
      ={{[γ]}}=∗ bkslots γ l fbs (λ i, if in_range o n i then Some 0 else f i).
  Proof.
    iIntros (Hle Hs) "#S [C B]". rewrite !bkfbytes_range // /bkslots.
    iCombine "C B" as "CB". rewrite -!big_sepL_sep. iApply big_sepL_fupd.
    iApply (big_sepL_impl with "CB"). iIntros "!>" (i fb _) "[C B]". rewrite /in_range.
    case_bool_decide as Hi; [|by iFrame]. rewrite (Hs i Hi) /=.
    iDestruct (bkb_in_alloc with "B") as "[B #W]".
    iMod (vc_deposit with "S [$C $B]") as "$". by iFrame "W".
  Qed.

  Lemma bkslots_withdraw γ bk l fbs f (o n: nat) :
    (o + n ≤ length fbs)%nat → (∀ i, o ≤ i < o + n → f i = Some 0) →
    vc_sto γ (bkb bk) ⊢ bkslots γ l fbs f ={{[γ]}}=∗
      bkslots γ l fbs (λ i, if in_range o n i then None else f i) ∗
      bkfbytes bk (l +ₗ o) (list_slice o n fbs).
  Proof.
    iIntros (Hle Hs) "#S C". rewrite !bkfbytes_range // /bkslots -big_sepL_sep.
    iApply big_sepL_fupd. iApply (big_sepL_impl with "C"). iIntros "!>" (i fb _) "C".
    rewrite /in_range. case_bool_decide as Hi; [|by iFrame]. rewrite (Hs i Hi) /=.
    iDestruct "C" as "[C _]". iMod (vc_withdraw with "S C") as "[$ >$]". done.
  Qed.

  (** A reference agrees with the stored byte of its slot, which is not [None]. *)
  Lemma bkslots_agree γ bk l fbs f (o: nat) fbs' :
    (o + length fbs' ≤ length fbs)%nat →
    bkslots γ l fbs f -∗ bkfbytes (γ :: bk) (l +ₗ o) fbs' -∗
      ⌜∀ j fb', fbs' !! j = Some fb' → fbs !! (o + j)%nat = Some fb' ∧
         ∃ k, f (o + j)%nat = Some (S k)⌝.
  Proof.
    iIntros (Hle) "C B". iIntros (j fb' Hj). have ? := lookup_lt_Some _ _ _ Hj.
    destruct (lookup_lt_is_Some_2 fbs (o + j)) as [fb Hfb]; [lia|].
    rewrite /bkslots (big_sepL_lookup _ _ (o + j) fb) //.
    rewrite /bkfbytes (big_sepL_lookup _ _ j fb') //= shift_thin_ptr_assoc_nat.
    iDestruct "B" as "[B _]".
    destruct (f (o + j)%nat) as [k|]; simpl; [|iDestruct (vc_empty_ref with "C B") as "[]"].
    iDestruct "C" as "[C _]". iDestruct (vc_agree with "C B") as %->. iDestruct (vc_ref_pos with "C B") as %?.
    iPureIntro. split; [done|]. exists (pred k). f_equal. lia.
  Qed.

  (** ** The fold of a byte of an unfolded union *)

  Lemma heap_mapsto_byte_excl l b b' : l ↦b [b] -∗ l ↦b [b'] -∗ False.
  Proof.
    rewrite !heap_mapsto_bytes_stw /heap_mapsto_stw /heap_mapsto_st_vec !big_sepL_singleton.
    iIntros "[H1 _] [H2 _]". iApply (heap_mapsto_st_excl with "H1 H2").
  Qed.

  (** A stored plain byte excludes a byte of the same location in memory. *)
  Lemma vc_counter_mem_excl E γ bk l b b' n :
    ↑bkN ⊆ E → {[γ]} ⊆ E →
    bk_wf bk -∗ vc_sto γ (bkb bk) -∗ vc_counter γ l (inr b) n -∗ l ↦b [b'] ={E}=∗ False.
  Proof.
    iIntros (HE Hγ) "#BK #S C Pt".
    iAssert (vc_counter γ l (inr b) n &&{E}&&> l ↦b [b])%I as "G".
    { iApply (guards_transitive _ _ (bkb bk l (inr b)) with "[] []").
      - iApply (guards_weaken_mask {[γ]}); [done|]. iApply guards_remove_later_rhs.
        iApply (vc_counter_guard with "S").
      - iDestruct (bkfbytes_guard E bk l (inr <$> [b]) HE with "BK") as "G".
        rewrite gfbytes_bytes /bkfbytes big_sepL_singleton shift_thin_ptr_0. iApply "G". }
    iMod (guards_open with "G C") as "[Pt' _]"; [done|].
    iDestruct (heap_mapsto_byte_excl with "Pt Pt'") as "[]".
  Qed.

  Local Lemma big_sepL_vc_refn {A} γ l fb (cs: list A) :
    ([∗ list] _ ∈ cs, vc_ref γ l fb) ⊢ vc_refn γ l fb (length cs).
  Proof.
    rewrite /vc_refn. induction cs as [|c cs IH]; simpl; [by iIntros|].
    iIntros "[$ H]". by iApply IH.
  Qed.

  (** The bytes [cov] of the valid fields that cover a byte of an unfolded union at the
      backend [γ :: bk], with the slot [s] of the byte (its stored byte [fb]), give the byte at
      the backend [bk]: the byte of the fields, or the stored byte if no field covers it. *)
  Lemma ubyte_fold E γ bk lk (fb: fbyte) (s: option nat) (cov: list fbyte) :
    ↑bkN ⊆ E → {[γ]} ⊆ E →
    (s = None → cov ≠ []) → (∀ n, s = Some n → n = length cov) →
    (length cov ≤ 1 ∨ Forall is_plain cov) →
    bk_wf bk -∗ vc_sto γ (bkb bk) -∗ bkslot γ lk fb s -∗
      ([∗ list] c ∈ cov, bkfbx (γ :: bk) lk c) ={E}=∗
      ∃ fbu, ⌜Forall (λ c, c = fbu) cov ∧ (cov = [] → fbu = fb)⌝ ∗ bkfbx bk lk fbu.
  Proof.
    iIntros (HE Hγ Hne Hn Hc) "#BK #S Sl Cs".
    destruct cov as [|c [|c2 cov]].
    - (* No field covers the byte: withdraw it. *)
      destruct s as [n|]; [|by destruct Hne]. rewrite (Hn n eq_refl).
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [done|]. iDestruct "Sl" as "[Sl _]".
      iMod (vc_withdraw with "S Sl") as "[_ >B]". iMod "Cl" as "_". iModIntro.
      iExists fb. iSplit; [done|]. by iRight.
    - (* One field: its byte; a reference is retired with the stored byte. *)
      rewrite big_sepL_singleton.
      iAssert (|={E}=> bkfbx bk lk c)%I with "[Sl Cs]" as ">B".
      { iDestruct "Cs" as "[M|T]"; [by iLeft|]. simpl. iDestruct "T" as "[T _]".
        destruct s as [n|]; simpl; [|by iDestruct (vc_empty_ref with "Sl T") as "[]"].
        iDestruct "Sl" as "[Sl _]". rewrite (Hn n eq_refl). iDestruct (vc_agree with "Sl T") as %<-.
        iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [done|].
        iMod (vc_fold _ _ _ _ 1 with "S [$Sl T]") as "[_ >B]"; [by rewrite /vc_refn /= right_id|].
        iMod "Cl" as "_". iModIntro. by iRight. }
      iModIntro. iExists c. iFrame "B". iPureIntro. split; [by constructor|done].
    - (* Several fields: they are plain, their bytes are references of the stored byte. *)
      destruct Hc as [Hc|Hc]; [simpl in Hc; lia|].
      apply Forall_cons in Hc as [[b1 ->] Hc]. apply Forall_cons in Hc as [[b2 ->] Hc].
      rewrite !big_sepL_cons. iDestruct "Cs" as "(C1 & C2 & Cs)".
      destruct s as [n|]; last first.
      { iExFalso. simpl. iDestruct "C1" as "[M1|[T1 _]]"; [|by iDestruct (vc_empty_ref with "Sl T1") as "[]"].
        iDestruct "C2" as "[M2|[T2 _]]"; [|by iDestruct (vc_empty_ref with "Sl T2") as "[]"].
        iApply (heap_mapsto_byte_excl with "M1 M2"). }
      simpl. iDestruct "Sl" as "[Sl _]". iDestruct "C1" as "[M1|[T1 _]]".
      { iDestruct "C2" as "[M2|[T2 _]]"; [iExFalso; iApply (heap_mapsto_byte_excl with "M1 M2")|].
        iDestruct (vc_agree with "Sl T2") as %->.
        iMod (vc_counter_mem_excl with "BK S Sl M1") as "[]"; done. }
      iDestruct (vc_agree with "Sl T1") as %->.
      (* A byte in memory excludes the stored byte. *)
      iAssert (∀ b', bkfbx (γ :: bk) lk (inr b') -∗ vc_counter γ lk (inr b1) n ={E}=∗
        vc_counter γ lk (inr b1) n ∗ vc_ref γ lk (inr b1) ∗ ⌜b' = b1⌝)%I as "Tok".
      { iIntros (b') "[M|[T _]] C"; simpl.
        - iMod (vc_counter_mem_excl with "BK S C M") as "[]"; done.
        - iDestruct (vc_agree with "C T") as %[= ->]. by iFrame. }
      iMod ("Tok" with "C2 Sl") as "(Sl & T2 & ->)".
      iAssert (|={E}=> vc_counter γ lk (inr b1) n ∗ ([∗ list] _ ∈ cov, vc_ref γ lk (inr b1)) ∗
        ⌜Forall (λ c, c = inr b1) cov⌝)%I with "[Sl Cs]" as ">(Sl & Ts & %Hcov)".
      { clear Hn Hne. iInduction cov as [|c cov] "IH".
        { iModIntro. iFrame "Sl". iSplitR; [done|]. iPureIntro. constructor. }
        apply Forall_cons in Hc as [[b3 ->] Hc]. rewrite big_sepL_cons. iDestruct "Cs" as "[C Cs]".
        iMod ("Tok" with "C Sl") as "(Sl & T & ->)".
        iMod ("IH" with "[//] Sl Cs") as "($ & $ & %H)". iFrame. iPureIntro. by constructor. }
      rewrite (Hn n eq_refl).
      iMod (fupd_mask_subseteq {[γ]}) as "Cl"; [done|].
      iMod (vc_fold _ _ _ _ (length (inr b1 :: inr b1 :: cov)) with "S [$Sl T1 T2 Ts]") as "[_ >B]".
      { iDestruct (big_sepL_vc_refn with "Ts") as "Ts". rewrite /vc_refn /=. iFrame. }
      iMod "Cl" as "_". iModIntro. iExists (inr b1). iSplit; [|by iRight].
      iPureIntro. split; [by repeat constructor|done].
  Qed.
End bytes_backend.
