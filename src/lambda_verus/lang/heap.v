Require Import guarding.internal.na_invariants_fork.
From lrust.util Require Import atomic_lock_counter update.
From guarding Require Import guard factoring_props own_and.
From Coq.Arith Require Import PeanoNat.
From stdpp Require Import coPset.
From iris.algebra Require Import big_op gmap frac agree numbers.
From iris.algebra Require Import csum excl auth cmra_big_op.
From iris.algebra.lib Require Import gmap_view excl_auth.
From iris.bi Require Import fractional.
From iris.base_logic Require Export lib.own.
From iris.proofmode Require Export proofmode.
From iris.base_logic.lib Require Export ghost_map.
From lrust.lang Require Export fvalue.
From lrust.lang Require Export lang.
From lrust.util Require Export gmb_state.
From iris.prelude Require Import options.
Import uPred.

(** * The heap

Physical memory holds abstract bytes ([state' = gmap thin_ptr (lock_state * abyte)]). Its
ghost state is a ghost map from locations to a lock state and an abstract byte ([bval]),
which backs the byte points-to [l ↦b bs]. The physical memory is the authority of this
map, plus the read counts of the bank of guarded reads ([bytes_ctx]). There is no
physical cell heap: cells are a ghost layer over plain bytes, [typing/gcont.v]. *)

(** The namespace of the non-atomic accesses (guarded reads and writes). *)
Definition naN : namespace := nroot .@ "leaf_lifetime_logic" .@ "guarding".

Canonical Structure abyteO := leibnizO abyte.

(** The values of the byte region: a lock state and a byte. *)
Definition bval : Type := lock_state * abyte.

Definition heap_freeableUR : ucmra :=
  gmapUR block (prodR fracR (gmapR Z (exclR unitO))).

(** The camera of the byte region ([heap_bytes_name]): the byte map (a [gmap_view], as a
    [ghost_map]), and the [a] sides of the cells of the fancy bytes ([gmb_sstate],
    [util/gmb_state.v]; an a-store, [heap_cell_astore]), keyed by the cell ids. They are in
    one camera so that a conjunction of the bytes and the cell rights of disjoint values is
    their separating conjunction (the combination of guards of the shared bytes, see
    [design_docs/compound-read-share.md], §5.8). *)
Definition cell_aR : cmra := excl_authR (leibnizO (gmb_sstate thin_ptr FValue)).
Definition memR : cmra :=
  prodR (gmap_viewR thin_ptr (agreeR (leibnizO bval))) (gmapUR positive cell_aR).

Class heapGS Σ := HeapGS {
  #[global] heap_bytes_inG :: inG Σ memR;
  #[global] heap_freeable_inG :: inG Σ (authR heap_freeableUR);
  #[global] heap_bbank_inG :: inG Σ (gmap_viewR nat (agreeR (prodO (leibnizO (thin_ptr * list abyte))
    (laterO (iPropO Σ)))));
  heap_bytes_name : gname;
  heap_bbank_name : gname;
  heap_freeable_name : gname;
  atomic_threadpool: gname;
  atomic_lock_ctr_name: gname;
  (** The function heap ([st_fns]): a ghost map with persistent (discarded) fragments. *)
  #[global] heap_fns_inG :: ghost_mapG Σ block (Z * fn_entry);
  heap_fns_name : gname;
  (** The alignments of the allocations ([st_align]) and their base addresses: a ghost map
      with persistent (discarded) fragments ([alloc_align], [thin_ptr_in_alloc]). *)
  #[global] heap_align_inG :: ghost_mapG Σ block (nat * Z);
  heap_align_name : gname
}.

(** The address ranges of different blocks are disjoint: allocations are made at free
    addresses ([addr_free] in [AllocS]). *)
Definition addr_disjoint (σ : state') : Prop :=
  ∀ b1 b2 i, is_Some (σ !! (b1, i)) → is_Some (σ !! (b2, i)) → b1 = b2.

(** The function heap is well formed (MiniRust's [overlaps] check for the zero-sized
    function allocations, restricted to the live allocations): a function block is not
    [no_provenance] and has no bytes, a function address is valid, it is not the address of an
    allocated byte, and different functions have different addresses. *)
Definition fns_ok (σ : state) : Prop :=
  ∀ b a f, σ.(st_fns) !! b = Some (a, f) →
    b ≠ no_provenance ∧ ptr_valid (b, a) ∧
    (∀ i, σ.(st_mem) !! (b, i) = None) ∧
    (∀ b' i, is_Some (σ.(st_mem) !! (b', i)) → i ≠ a) ∧
    (∀ b' a' f', σ.(st_fns) !! b' = Some (a', f') → a = a' → b = b').

(** Every byte of the heap is at a valid address ([ptr_valid]), the bytes of a block
    are at contiguous addresses, and they span at most [isize::MAX] addresses: allocations
    are at valid ranges of an [isize] size ([AllocS]), and only [AllocS] and [FreeS] (of a
    whole block) change the domain of the heap. *)
Definition mem_blocks_ok (σ : state') : Prop :=
  (∀ l, is_Some (σ !! l) → ptr_valid l) ∧
  (∀ b i j k, is_Some (σ !! (b, i)) → is_Some (σ !! (b, j)) → i ≤ k ≤ j →
    is_Some (σ !! (b, k))) ∧
  (∀ b i j, is_Some (σ !! (b, i)) → is_Some (σ !! (b, j)) → i ≤ j →
    int_in_range isize (j - i + 1)).

(** The map [M] of the allocations records their alignments ([st_align]) and their base
    addresses: every live byte of a block is at or after its base, and the base byte of a
    block with a live byte is live (with [mem_blocks_ok], the bytes from the base to a live
    byte are live). *)
Definition heap_allocs_ok (σ : state) (M : gmap block (nat * Z)) : Prop :=
  (λ p, p.1) <$> M = σ.(st_align) ∧
  ∀ b a z i, M !! b = Some (a, z) → is_Some (σ.(st_mem) !! (b, i)) →
    z ≤ i ∧ is_Some (σ.(st_mem) !! (b, z)).

(** The freeable map [hF.1] has exactly the bytes of the heap, whose blocks are disjoint, valid
    and contiguous; the function heap is well formed; the map of the allocations [hF.2]
    describes the blocks. *)
Definition heap_freeable_rel (σ : state) (hF : heap_freeableUR * gmap block (nat * Z)) : Prop :=
  addr_disjoint σ.(st_mem) ∧
  (∀ blk qs, hF.1 !! blk = Some qs →
    qs.2 ≠ ∅ ∧ ∀ i, is_Some (σ.(st_mem) !! (blk, i)) ↔ is_Some (qs.2 !! i)) ∧
  fns_ok σ ∧ mem_blocks_ok σ.(st_mem) ∧ heap_allocs_ok σ hF.2.

Lemma heap_freeable_rel_empty b : heap_freeable_rel (State ∅ b ∅ ∅) (∅, ∅).
Proof.
  split_and!; [intros ?? i [? Hb]; by rewrite lookup_empty in Hb
    |intros ?? Hb; by rewrite lookup_empty in Hb|intros ??? Hb; by rewrite lookup_empty in Hb
    |split_and!; [intros ? [? Hb]|intros ???? [? Hb]|intros ??? [? Hb]]; by rewrite lookup_empty in Hb
    |split; [by rewrite fmap_empty|intros ???? Hb; by rewrite lookup_empty in Hb]].
Qed.

(** * The byte region *)
Section byte_defs.
  Context `{!heapGS Σ}.

  (** The authority of the byte region. *)
  Definition bheap (σA : state') : iProp Σ :=
    own heap_bytes_name
      (gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) (to_agree <$> σA), ε).

  (** The location [l], with lock state [st] and byte [b]. *)
  Definition heap_mapsto_st (st : lock_state) (l : thin_ptr) (b : abyte) : iProp Σ :=
    own heap_bytes_name
      (gmap_view_frag (V:=agreeR (leibnizO bval)) l (DfracOwn 1) (to_agree (st, b)), ε).

  Definition heap_mapsto_st_vec (st : lock_state) (l : thin_ptr) (bs : list abyte) : iProp Σ :=
    [∗ list] i ↦ b ∈ bs, heap_mapsto_st st (l +ₗ i) b.

  (** The location [l] is at or after the base address of its allocation (persistent: an
      allocation keeps its base). With a live byte at [l +ₗ n] ([0 ≤ n]), the bytes from [l]
      to [l +ₗ n] are live ([heap_ctx_offset_alive]). *)
  Definition thin_ptr_in_alloc (l : thin_ptr) : iProp Σ :=
    ∃ a z, l.1 ↪[heap_align_name]□ (a, z) ∗ ⌜z ≤ l.2⌝.

  (** The allocation witness of the bytes [bs] at [l]: [thin_ptr_in_alloc l] when [bs] is not
      empty. *)
  Definition heap_wit (l : thin_ptr) (bs : list abyte) : iProp Σ :=
    match bs with [] => True | _ :: _ => thin_ptr_in_alloc l end.

  (** The bytes [bs] at [l] with the lock state [st], and their allocation witness. *)
  Definition heap_mapsto_stw (st : lock_state) (l : thin_ptr) (bs : list abyte) : iProp Σ :=
    heap_mapsto_st_vec st l bs ∗ heap_wit l bs.

  (** The byte points-to: [l ↦b bs] owns the bytes [bs] at [l], [l +ₗ 1], ..., which are in
      the allocation of [l] ([heap_wit]). *)
  Definition heap_mapsto_bytes_def (l : thin_ptr) (bs : list abyte) : iProp Σ :=
    heap_mapsto_stw (RSt 0) l bs.
  Definition heap_mapsto_bytes_aux : seal (@heap_mapsto_bytes_def). Proof. by eexists. Qed.
  Definition heap_mapsto_bytes := unseal heap_mapsto_bytes_aux.
  Definition heap_mapsto_bytes_eq : @heap_mapsto_bytes = @heap_mapsto_bytes_def :=
    seal_eq heap_mapsto_bytes_aux.
End byte_defs.

Global Instance: Params (@heap_mapsto_bytes) 3 := {}.

Notation "l ↦b bs" := (heap_mapsto_bytes l bs) (at level 20) : bi_scope.

(** ** The bank of guarded reads of the byte region

A non-atomic read of bytes that are only _guarded_ ([G &&{↑naN; d}&&> l ↦b bs], as
in the sharing predicate of a shared reference) cannot keep the points-to across the
two steps of the read. As in the non-atomic map of lambda-Rust (its read bank),
the guard [G] is deposited in a bank for the duration of the read: an entry of the
bank records the range [(l, bs)] of the read, and holds [G] together with its guard
(and the later credits to open it). The physical lock states [σB] of the byte region
are those of the authoritative heap [σA] plus
the number of entries of the bank whose range contains the location ([bank_rel]); every
entry is a range that is being read in [σA] ([bank_wf]). A writer (which owns the
points-to of its range) learns that no entry overlaps its range by opening the guards
of the entries ([bbank_disj]): an overlapping entry would give a second points-to of one
of its locations. *)

Definition bbankR Σ : cmra :=
  gmap_viewR nat (agreeR (prodO (leibnizO (thin_ptr * list abyte)) (laterO (iPropO Σ)))).

(** The range of [n] bytes at [l] contains [l']. *)
Definition in_rng (l : thin_ptr) (n : nat) (l' : thin_ptr) : Prop := ∃ i : nat, (i < n)%nat ∧ l' = l +ₗ i.
Global Instance in_rng_dec l n l' : Decision (in_rng l n l').
Proof.
  destruct (thin_ptr_range_dec l n l') as [[i [??]]|Hn]; [left; by exists i|].
  right. intros (i & ? & ?). by eapply Hn.
Qed.

(** The number of entries of the bank (with ranges [R]) whose range contains [l']. *)
Definition bcnt (R : gmap nat (thin_ptr * list abyte)) (l' : thin_ptr) : nat :=
  size (filter (λ kv : nat * (thin_ptr * list abyte), in_rng kv.2.1 (length kv.2.2) l') R).

Definition adj_ls (c : nat) (ls : lock_state) : lock_state :=
  match ls with RSt n => RSt (n + c) | WSt => WSt end.

(** The physical byte region [σB] is the authoritative one [σA] with the read counts of
    the bank added. *)
Definition bank_rel (R : gmap nat (thin_ptr * list abyte)) (σA σB : state') : Prop :=
  ∀ l', σB !! l' = (λ p, (adj_ls (bcnt R l') p.1, p.2)) <$> σA !! l'.

(** The range of each entry is being read, with its bytes. *)
Definition bank_wf (R : gmap nat (thin_ptr * list abyte)) (σA : state') : Prop :=
  ∀ i e, R !! i = Some e → mem_range is_reading σA e.1 e.2.

(** No entry overlaps the [n] bytes at [l]. *)
Definition bank_disj (R : gmap nat (thin_ptr * list abyte)) (l : thin_ptr) (n : nat) : Prop :=
  ∀ i e, R !! i = Some e → ∀ j : nat, (j < n)%nat → ¬ in_rng e.1 (length e.2) (l +ₗ j).

Section bank_defs.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.

  Definition bbank_elt (r : thin_ptr * list abyte) (G : iProp Σ)
      : prodO (leibnizO (thin_ptr * list abyte)) (laterO (iPropO Σ)) := (r, Next G).

  Definition bbank_auth (M : gmap nat ((thin_ptr * list abyte) * iProp Σ)) : iProp Σ :=
    own heap_bbank_name (gmap_view_auth (DfracOwn 1)
      ((λ e, to_agree (bbank_elt e.1 e.2)) <$> M)).

  (** An entry holds [G], a guard of some [P] by [G], and the knowledge that [P] contains
      the points-to of the locations of the range of the entry. *)
  Definition bbank_entry (e : (thin_ptr * list abyte) * iProp Σ) : iProp Σ :=
    e.2 ∗ ∃ P d, £d ∗ (e.2 &&{↑naN; d}&&> P) ∗
      □ (P -∗ ∃ bvs : list bval, ⌜length bvs = length e.1.2⌝ ∗
           [∗ list] i ↦ bv ∈ bvs, heap_mapsto_st bv.1 (e.1.1 +ₗ i) bv.2).

  (** The ghost state of the byte region, at the physical byte region [σB]. *)
  Definition bytes_ctx (σB : state') : iProp Σ :=
    ∃ (σA : state') (M : gmap nat ((thin_ptr * list abyte) * iProp Σ)),
      ⌜bank_rel (fst <$> M) σA σB⌝ ∗ ⌜bank_wf (fst <$> M) σA⌝ ∗
      bheap σA ∗ bbank_auth M ∗ ([∗ map] e ∈ M, bbank_entry e).

  (** The token of a guarded read in progress, of the bytes [bs] at [l], whose guard
      [G] is in the bank. *)
  Definition bread_tok (i : nat) (l : thin_ptr) (bs : list abyte) (G : iProp Σ) : iProp Σ :=
    own heap_bbank_name (gmap_view_frag i (DfracOwn 1) (to_agree (bbank_elt (l, bs) G))).
End bank_defs.

Section definitions.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Context `{!na_invG Σ}.
  Context `{!alc_logicG Σ}.
  
  Fixpoint inter (i0 : Z) (n : nat) : gmapR Z (exclR unitO) :=
    match n with O => ∅ | S n => <[i0 := Excl ()]>(inter (i0+1) n) end.

  Definition heap_freeable_def (l : thin_ptr) (q : Qp) (n: nat) : iProp Σ :=
    own heap_freeable_name (◯ {[ l.1 := (q, inter (l.2) n) ]}).
  Definition heap_freeable_aux : seal (@heap_freeable_def). Proof. by eexists. Qed.
  Definition heap_freeable := unseal heap_freeable_aux.
  Definition heap_freeable_eq : @heap_freeable = @heap_freeable_def :=
    seal_eq heap_freeable_aux.
  
  Definition heap_ato_ctx : iProp Σ := 
      na_invariants_fork.na_own atomic_threadpool ⊤ ∗ atomic_lock_ctr atomic_lock_ctr_name 0 ⊤.


  Definition heap_maps_ctx (σ : state') : iProp Σ := bytes_ctx σ.

  Definition heap_ctx (σ:state) : iProp Σ :=
    (∃ hF, heap_maps_ctx σ.(st_mem)
         ∗ own heap_freeable_name (● hF.1)
         ∗ ⌜heap_freeable_rel σ hF⌝
         ∗ (match σ.(st_lock) with true => True | false => heap_ato_ctx end)
         ∗ ghost_map_auth heap_fns_name 1 σ.(st_fns)
         ∗ ghost_map_auth heap_align_name 1 hF.2)%I.

  (** The allocation of the block of [l] was made with the alignment [a] (persistent: the
      entries of [st_align] are never changed). *)
  Definition alloc_align (l : thin_ptr) (a : nat) : iProp Σ := ∃ z, l.1 ↪[heap_align_name]□ (a, z).

  Global Instance alloc_align_persistent l a : Persistent (alloc_align l a).
  Proof. rewrite /alloc_align. apply _. Qed.
  Global Instance alloc_align_timeless l a : Timeless (alloc_align l a).
  Proof. rewrite /alloc_align. apply _. Qed.
  Global Instance thin_ptr_in_alloc_persistent l : Persistent (thin_ptr_in_alloc l).
  Proof. rewrite /thin_ptr_in_alloc. apply _. Qed.
  Global Instance thin_ptr_in_alloc_timeless l : Timeless (thin_ptr_in_alloc l).
  Proof. rewrite /thin_ptr_in_alloc. apply _. Qed.

  Lemma thin_ptr_in_alloc_shift l (i : Z) : 0 ≤ i → thin_ptr_in_alloc l -∗ thin_ptr_in_alloc (l +ₗ i).
  Proof. iIntros (?) "(%a & %z & H & %)". iExists a, z. iFrame. iPureIntro. simpl. lia. Qed.

  Global Instance heap_wit_persistent l bs : Persistent (heap_wit l bs).
  Proof. destruct bs; apply _. Qed.
  Global Instance heap_wit_timeless l bs : Timeless (heap_wit l bs).
  Proof. destruct bs; apply _. Qed.

  Lemma heap_wit_length l bs bs' : length bs = length bs' → heap_wit l bs ⊣⊢ heap_wit l bs'.
  Proof. by destruct bs, bs'. Qed.

  Lemma heap_wit_app l bs1 bs2 :
    heap_wit l (bs1 ++ bs2) ⊣⊢ heap_wit l bs1 ∗ heap_wit (l +ₗ length bs1) bs2.
  Proof.
    destruct bs1 as [|b1 bs1]; simpl.
    - rewrite ?shift_thin_ptr_0_nat ?shift_thin_ptr_0. iSplit; [by iIntros "$"|by iIntros "[_ $]"].
    - iSplit; [|by iIntros "[$ _]"]. iIntros "#H". iSplit; [done|].
      destruct bs2; [done|]. iApply (thin_ptr_in_alloc_shift with "H"). lia.
  Qed.

  (** The allocation witness of the bytes at [l] (the bytes after [l], [i ≥ 0], are in the
      allocation of [l]). *)
  Lemma heap_wit_shift l bs (i : Z) : 0 ≤ i → thin_ptr_in_alloc l -∗ heap_wit (l +ₗ i) bs.
  Proof. iIntros (?) "#H". destruct bs; [done|]. by iApply thin_ptr_in_alloc_shift. Qed.
         
End definitions.

(** The a-store of the cells of the fancy bytes: the [a] side of the cell with key [k] is
    the element [{[k := a]}] of the second component of the camera of the byte region. *)
Section cell_astore.
  Context `{!heapGS Σ}.

  Program Definition heap_cell_astore : gmb_astore Σ (gmb_sstate thin_ptr FValue) := {|
    gas_own k a := own heap_bytes_name ((ε, {[k := a]}) : memR) |}.
  Next Obligation.
    intros k a b Hab. apply own_proper. split; [done|]. simpl. by apply (ne_proper (singletonM k)).
  Qed.
  Next Obligation. intros k a b. by rewrite -own_op -pair_op left_id singleton_op. Qed.
  Next Obligation.
    intros k a. iIntros "H". iDestruct (own_valid with "H") as %[_ Hv]. simpl in Hv.
    by apply singleton_valid in Hv.
  Qed.
  Next Obligation.
    intros k a b Hab. iIntros "H". iApply (own_update with "H").
    apply prod_update; simpl; [done|]. by apply singleton_update.
  Qed.
  Next Obligation.
    intros I a HI Ha. iMod (own_unit memR heap_bytes_name) as "U".
    iMod (own_updateP (λ y : memR, ∃ k, I k ∧ y = (ε, {[k := a]})) with "U") as (y) "[%Hy H]".
    { apply (prod_updateP (ε =.) (λ m', ∃ i, I i ∧ m' = <[i:=a]> (∅ : gmapUR positive cell_aR) ∧
          (∅ : gmapUR positive cell_aR) !! i = None)).
      - by apply cmra_update_updateP.
      - by apply alloc_updateP_strong'.
      - intros y1 m' <- (k & Hk & -> & _). exists k. split; [done|]. by rewrite insert_empty. }
    destruct Hy as (k & Hk & ->). iModIntro. iExists k. by iFrame.
  Qed.
  Next Obligation.
    intros k a b. iIntros "H". iDestruct (and_own_discrete_ucmra with "H") as ([z1 z2]) "[Z [%Ha %Hb]]".
    apply prod_included in Ha as [_ Ha], Hb as [_ Hb]. simpl in Ha, Hb.
    apply singleton_included_l in Ha as (c & Hc & Hac), Hb as (c' & Hc' & Hbc).
    rewrite Hc in Hc'. apply (inj Some) in Hc'.
    iExists c. iSplitL.
    - iApply (own_mono with "Z"). apply prod_included. split; [apply ucmra_unit_least|].
      simpl. rewrite singleton_included_l. exists c. by split.
    - iPureIntro. rewrite -Hc' in Hbc. split; by apply Some_included_total.
  Qed.
  Next Obligation. intros. apply point_prop_own. Qed.
End cell_astore.

Global Typeclasses Opaque heap_freeable.
Global Instance: Params (@heap_freeable) 5 := {}.

Notation "†{ q } l … n" := (heap_freeable l q n)
  (at level 20, q at level 50, format "†{ q } l … n") : bi_scope.
Notation "† l … n" := (heap_freeable l 1 n) (at level 20) : bi_scope.

Section heap.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Context `{!na_invG Σ}.
  Context `{!alc_logicG Σ}.
  Implicit Types P Q : iProp Σ.
  Implicit Types σ : state.
  Implicit Types E : coPset.

  Global Instance heap_freeable_timeless q l n : Timeless (†{q}l…n).
  Proof. rewrite heap_freeable_eq /heap_freeable_def. apply _. Qed.

  (*Lemma heap_mapsto_agree l v1 v2 : l ↦ v1 ∗ l ↦ v2 ⊢ ⌜v1 = v2⌝.
  Proof.
    rewrite heap_mapsto_eq -own_op -auth_frag_op own_valid discrete_valid.
    eapply pure_elim; [done|]=> /auth_frag_valid /=.
    rewrite singleton_op -pair_op singleton_valid=> -[? /to_agree_op_inv_L->]; eauto.
  Qed.*)

  Lemma inter_lookup_Some i j (n : nat):
    i ≤ j < i+n → inter i n !! j = Excl' ().
  Proof.
    revert i. induction n as [|n IH]=>/= i; first lia.
    rewrite lookup_insert_Some. destruct (decide (i = j)); naive_solver lia.
  Qed.
  Lemma inter_lookup_None i j (n : nat):
    j < i ∨ i+n ≤ j → inter i n !! j = None.
  Proof.
    revert i. induction n as [|n IH]=>/= i; first by rewrite lookup_empty.
    rewrite lookup_insert_None. naive_solver lia.
  Qed.
  Lemma inter_op i n n' : inter i n ⋅ inter (i+n) n' ≡ inter i (n+n').
  Proof.
    intros j. rewrite lookup_op.
    destruct (decide (i ≤ j < i+n)); last destruct (decide (i+n ≤ j < i+n+n')).
    - by rewrite (inter_lookup_None (i+n) j n') ?inter_lookup_Some; try lia.
    - by rewrite (inter_lookup_None i j n) ?inter_lookup_Some; try lia.
    - by rewrite !inter_lookup_None; try lia.
  Qed.
  Lemma inter_valid i n : ✓ inter i n.
  Proof. revert i. induction n as [|n IH]=>i; first done. by apply insert_valid. Qed.

  Lemma heap_freeable_op_eq l q1 q2 n n' :
    †{q1}l…n ∗ †{q2}l+ₗ n … n' ⊣⊢ †{q1+q2}l…(n+n').
  Proof.
    by rewrite heap_freeable_eq /heap_freeable_def -own_op -auth_frag_op
      singleton_op -pair_op inter_op.
  Qed.

  (** Properties about heap_freeable_rel and heap_freeable *)
  Lemma heap_freeable_rel_None σ l hF :
    (∀ m : Z, σ.(st_mem) !! (l +ₗ m) = None) → heap_freeable_rel σ hF →
    hF.1 !! l.1 = None.
  Proof.
    intros FRESH (_ & REL & _). apply eq_None_not_Some. intros [[q s] [Hsne REL']%REL].
    destruct (map_choose s) as [i []%REL'%not_eq_None_Some]; first done.
    move: (FRESH (i - l.2)). by rewrite /shift_thin_ptr Zplus_minus.
  Qed.

  Lemma heap_freeable_is_Some σ hF l n i :
    heap_freeable_rel σ hF →
    hF.1 !! l.1 = Some (1%Qp, inter (l.2) n) →
    is_Some (σ.(st_mem) !! (l +ₗ i)) ↔ 0 ≤ i ∧ i < n.
  Proof.
    destruct l as [b j]; rewrite /shift_thin_ptr /=. intros (_ & REL & _) Hl.
    destruct (REL b (1%Qp, inter j n)) as [_ ->]; simpl in *; auto.
    destruct (decide (0 ≤ i ∧ i < n)).
    - rewrite is_Some_alt inter_lookup_Some; lia.
    - rewrite is_Some_alt inter_lookup_None; lia.
  Qed.

  Lemma is_Some_init_mem (σ : state') l n k :
    is_Some (init_mem l n σ !! k) → (k.1 = l.1 ∧ l.2 ≤ k.2 < l.2 + n) ∨ is_Some (σ !! k).
  Proof.
    destruct (decide (k.1 = l.1 ∧ l.2 ≤ k.2 < l.2 + n)) as [|Hn]; [by left|].
    rewrite lookup_init_mem_ne; [by right|]. lia.
  Qed.

  Lemma is_Some_free_mem (σ : state') l n k : is_Some (free_mem l n σ !! k) → is_Some (σ !! k).
  Proof.
    revert l. induction n as [|n IH]; intros l; simpl; [done|].
    rewrite lookup_delete_is_Some. intros [_ ?]. by eapply IH.
  Qed.

  (** A byte allocation in a block that is not a function block, at addresses that are not
      function addresses, keeps the function heap well formed. *)
  Lemma fns_ok_init_mem l n σ :
    σ.(st_fns) !! l.1 = None → fn_addrs_free σ l.2 n → fns_ok σ →
    fns_ok (init_mem l n $σ σ).
  Proof.
    intros Hfb Hfa Hfns b a f Hb. simpl in Hb. destruct (Hfns b a f Hb) as (? & ? & Hnb & Hna & Hd).
    split_and!; [done|done| | |done]; simpl.
    - intros i. rewrite lookup_init_mem_ne; [apply Hnb|]. left. simpl. intros Heq. congruence.
    - intros b' i [Hi|Hi]%is_Some_init_mem; simpl in *; [|by eapply Hna].
      intros Heq. subst i. apply (Hfa b a f Hb). lia.
  Qed.

  Lemma fns_ok_free_mem l n σ : fns_ok σ → fns_ok (free_mem l n $σ σ).
  Proof.
    intros Hfns b a f Hb. simpl in Hb. destruct (Hfns b a f Hb) as (? & ? & Hnb & Hna & Hd).
    split_and!; [done|done| | |done]; simpl.
    - intros i. apply eq_None_not_Some. intros Hs%is_Some_free_mem.
      rewrite Hnb in Hs. by destruct Hs.
    - intros b' i Hs%is_Some_free_mem. by eapply Hna.
  Qed.

  Lemma heap_freeable_rel_init_mem l h n al σ:
    n ≠ O → int_in_range isize n → ptr_valid_range l n →
    (∀ m : Z, σ.(st_mem) !! (l +ₗ m) = None) → addr_free σ.(st_mem) l.2 n →
    σ.(st_fns) !! l.1 = None → fn_addrs_free σ l.2 n →
    heap_freeable_rel σ h →
    heap_freeable_rel (State (init_mem l n σ.(st_mem)) σ.(st_lock) σ.(st_fns)
                        (<[l.1 := al]> σ.(st_align)))
                      (<[l.1 := (1%Qp, inter (l.2) n)]> h.1, <[l.1 := (al, l.2)]> h.2).
  Proof.
    move=> Hvlnil Hn Hvr FRESH Hfree Hfb Hfa
      [Hdisj [REL [Hfns [[Hval [Hcont Hext]] [Hal Hbase]]]]].
    have Hblk : ∀ i, is_Some (σ.(st_mem) !! (l.1, i)) → False.
    { intros i. replace (l.1,i) with (l +ₗ (i - l.2)) by (rewrite /shift_thin_ptr; f_equal; lia).
      by rewrite FRESH => -[]. }
    split; [|split; [|split; [by apply (fns_ok_init_mem l n σ)|split; [split; [|split]|]]]].
    6:{ split; [by rewrite fmap_insert Hal|]. simpl.
      intros b a z i. rewrite lookup_insert_Some. intros [[<- [= <- <-]]|[Hb Hbz]] Hi.
      - apply is_Some_init_mem in Hi as [[_ ?]|Hi]; [|by destruct (Hblk _ Hi)].
        simpl in *. split; [lia|]. rewrite lookup_init_mem /=; [by eexists|done|lia].
      - rewrite lookup_init_mem_ne /= in Hi; [|left; simpl; congruence].
        rewrite lookup_init_mem_ne /=; [|left; simpl; congruence]. by eapply Hbase. }
    3:{ intros [b i] [[? ?]|Hi]%is_Some_init_mem; simpl in *; [|by apply Hval].
      move: Hvr. rewrite /ptr_valid /ptr_valid_range /=. lia. }
    3:{ intros b i j k Hi Hj Hk.
      destruct (decide (b = l.1)) as [->|Hb].
      - apply is_Some_init_mem in Hi as [[_ ?]|Hi]; [|by destruct (Hblk _ Hi)].
        apply is_Some_init_mem in Hj as [[_ ?]|Hj]; [|by destruct (Hblk _ Hj)].
        simpl in *. rewrite lookup_init_mem //=. lia.
      - simpl in Hi, Hj |- *. rewrite lookup_init_mem_ne /=; [|left; simpl; congruence].
        rewrite lookup_init_mem_ne /= in Hi; [|left; simpl; congruence].
        rewrite lookup_init_mem_ne /= in Hj; [|left; simpl; congruence]. by apply (Hcont _ i j). }
    3:{ intros b i j Hi Hj Hij.
      destruct (decide (b = l.1)) as [->|Hb].
      - apply is_Some_init_mem in Hi as [[_ ?]|Hi]; [|by destruct (Hblk _ Hi)].
        apply is_Some_init_mem in Hj as [[_ ?]|Hj]; [|by destruct (Hblk _ Hj)].
        simpl in *. move: Hn. rewrite /int_in_range. destruct (int_signed isize); lia.
      - simpl in Hi, Hj. rewrite lookup_init_mem_ne /= in Hi; [|left; simpl; congruence].
        rewrite lookup_init_mem_ne /= in Hj; [|left; simpl; congruence]. by apply (Hext b i j). }
    { intros b1 b2 i H1%is_Some_init_mem H2%is_Some_init_mem; simpl in *.
      destruct H1 as [[-> ?]|H1], H2 as [[-> ?]|H2]; [done| | |by eapply Hdisj].
      - exfalso. rewrite Hfree in H2; [by destruct H2|lia].
      - exfalso. rewrite Hfree in H1; [by destruct H1|lia]. }
    move=> blk qs /lookup_insert_Some [[<- <-]|[??]].
    - split.
      { destruct n as [|n]; simpl in *; [done|]. apply: insert_non_empty. }
      intros i. destruct (decide (l.2 ≤ i ∧ i < l.2 + n)).
      + rewrite inter_lookup_Some // lookup_init_mem; naive_solver.
      + rewrite inter_lookup_None; last lia. rewrite lookup_init_mem_ne /=; last lia.
        replace (l.1,i) with (l +ₗ (i - l.2)) by (rewrite /shift_thin_ptr; f_equal; lia).
        by rewrite FRESH !is_Some_alt.
    - destruct (REL blk qs) as [? Hs]; auto.
      split; [done|]=> i. by rewrite -Hs lookup_init_mem_ne; last auto.
  Qed.

  Lemma heap_freeable_rel_free_mem σ hF n l :
    hF.1 !! l.1 = Some (1%Qp, inter (l.2) n) →
    heap_freeable_rel σ hF →
    heap_freeable_rel (free_mem l n $σ σ) (delete (l.1) hF.1, hF.2).
  Proof.
    intros Hl [Hdisj [REL [Hfns [[Hval [Hcont Hext]] [Hal Hbase]]]]].
    have Hgone : ∀ i, is_Some (free_mem l n σ.(st_mem) !! (l.1, i)) → False.
    { intros i Hi. apply is_Some_free_mem in Hi as Hi'.
      destruct (REL _ _ Hl) as [_ REL']. move: Hi'. rewrite REL' /= => Hi'.
      destruct (decide (l.2 ≤ i < l.2 + n)).
      - move: Hi. rewrite lookup_free_mem //. by intros [].
      - rewrite inter_lookup_None in Hi'; [by destruct Hi'|lia]. }
    split; [|split; [|split; [by apply fns_ok_free_mem|split; [split; [|split]|]]]].
    6:{ split; [done|]. simpl. intros b a z i Hbz Hi.
      destruct (decide (b = l.1)) as [->|Hb]; [by destruct (Hgone _ Hi)|].
      have Hb' : l.1 ≠ b by congruence.
      rewrite lookup_free_mem_ne // in Hi. rewrite lookup_free_mem_ne //. by eapply Hbase. }
    { intros b1 b2 i H1%is_Some_free_mem H2%is_Some_free_mem. by eapply Hdisj. }
    - intros b qs; rewrite lookup_delete_Some=> -[NEQ ?].
      destruct (REL b qs) as [? REL']; auto.
      split; [done|]=> i. by rewrite -REL' lookup_free_mem_ne.
    - intros l' ?%is_Some_free_mem. by apply Hval.
    - intros b i j k Hi Hj Hk. destruct (decide (b = l.1)) as [->|Hb].
      + by destruct (Hgone _ Hi).
      + have Hb' : l.1 ≠ b by congruence.
        rewrite lookup_free_mem_ne //. rewrite lookup_free_mem_ne // in Hi.
        rewrite lookup_free_mem_ne // in Hj. by apply (Hcont _ i j).
    - intros b i j ?%is_Some_free_mem ?%is_Some_free_mem. by apply (Hext b).
  Qed.


End heap.


Section bytes.
  Context `{!heapGS Σ}.
  Implicit Types σA σB : gmap thin_ptr (lock_state * abyte).
  Implicit Types bs : list abyte.

  (** ** Structural lemmas *)
  Global Instance heap_mapsto_st_timeless st l b : Timeless (heap_mapsto_st st l b).
  Proof. rewrite /heap_mapsto_st. apply _. Qed.

  Global Instance heap_mapsto_bytes_timeless l bs : Timeless (l ↦b bs).
  Proof.
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw /heap_mapsto_st_vec.
    apply _.
  Qed.

  Lemma heap_mapsto_bytes_nil l : l ↦b [] ⊣⊢ True.
  Proof.
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw /heap_mapsto_st_vec /=.
    iSplit; [by iIntros|by iIntros "_"].
  Qed.

  (** The points-to of non-empty bytes gives the allocation witness of their location. *)
  Lemma heap_mapsto_bytes_in_alloc l bs : bs ≠ [] → l ↦b bs ⊢ l ↦b bs ∗ thin_ptr_in_alloc l.
  Proof.
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw.
    destruct bs; [done|]. by iIntros (_) "[$ #$]".
  Qed.

  Lemma heap_mapsto_st_vec_app st l bs1 bs2 :
    heap_mapsto_st_vec st l (bs1 ++ bs2) ⊣⊢
    heap_mapsto_st_vec st l bs1 ∗ heap_mapsto_st_vec st (l +ₗ length bs1) bs2.
  Proof.
    rewrite /heap_mapsto_st_vec big_sepL_app.
    do 2 f_equiv. intros k b. by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  Lemma heap_mapsto_st_vec_cons st l b bs :
    heap_mapsto_st_vec st l (b :: bs) ⊣⊢
    heap_mapsto_st st l b ∗ heap_mapsto_st_vec st (l +ₗ 1) bs.
  Proof.
    rewrite (heap_mapsto_st_vec_app _ _ [b] bs) /heap_mapsto_st_vec /=.
    by rewrite shift_thin_ptr_0 right_id.
  Qed.

  Lemma heap_mapsto_bytes_app l bs1 bs2 :
    l ↦b (bs1 ++ bs2) ⊣⊢ l ↦b bs1 ∗ (l +ₗ length bs1) ↦b bs2.
  Proof.
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw
      heap_mapsto_st_vec_app heap_wit_app.
    iSplit; [iIntros "[[$ $] [$ $]]"|iIntros "[[$ $] [$ $]]"].
  Qed.

  Lemma heap_mapsto_bytes_cons l b bs :
    l ↦b (b :: bs) ⊣⊢ l ↦b [b] ∗ (l +ₗ 1) ↦b bs.
  Proof. by rewrite (heap_mapsto_bytes_app l [b] bs). Qed.

  Lemma heap_mapsto_bytes_stw l bs : l ↦b bs ⊣⊢ heap_mapsto_stw (RSt 0) l bs.
  Proof. by rewrite heap_mapsto_bytes_eq. Qed.

  Local Lemma bown_op (a b : gmap_viewR thin_ptr (agreeR (leibnizO bval))) :
    own heap_bytes_name ((a ⋅ b, ε) : memR) ⊣⊢
      own heap_bytes_name ((a, ε) : memR) ∗ own heap_bytes_name ((b, ε) : memR).
  Proof. by rewrite -own_op -pair_op ucmra_unit_left_id. Qed.

  Local Lemma bown_update (a b : gmap_viewR thin_ptr (agreeR (leibnizO bval))) :
    a ~~> b → own heap_bytes_name ((a, ε) : memR) ==∗ own heap_bytes_name ((b, ε) : memR).
  Proof. iIntros (?) "H". iApply (own_update with "H"). by apply prod_update. Qed.

  Local Lemma bown_valid (a : gmap_viewR thin_ptr (agreeR (leibnizO bval))) :
    own heap_bytes_name ((a, ε) : memR) -∗ ⌜✓ a⌝.
  Proof. iIntros "H". by iDestruct (own_valid with "H") as %[? _]. Qed.

  Local Lemma bown_valid_2 (a b : gmap_viewR thin_ptr (agreeR (leibnizO bval))) :
    own heap_bytes_name ((a, ε) : memR) -∗ own heap_bytes_name ((b, ε) : memR) -∗ ⌜✓ (a ⋅ b)⌝.
  Proof. iIntros "A B". iApply bown_valid. rewrite bown_op. iFrame. Qed.

  Lemma heap_mapsto_st_ne st st' l l' b b' :
    heap_mapsto_st st l b -∗ heap_mapsto_st st' l' b' -∗ ⌜l ≠ l'⌝.
  Proof.
    iIntros "H1 H2". iDestruct (bown_valid_2 with "H1 H2") as %Hv.
    iPureIntro. intros <-.
    apply gmap_view_frag_op_valid in Hv as [Hq _]. by apply dfrac_valid_own_r in Hq.
  Qed.

  Lemma heap_mapsto_st_excl st st' l b b' :
    heap_mapsto_st st l b -∗ heap_mapsto_st st' l b' -∗ False.
  Proof. iIntros "H1 H2". by iDestruct (heap_mapsto_st_ne with "H1 H2") as %?. Qed.

  (** ** Single locations *)
  Lemma heap_mapsto_st_lookup σA l ls b :
    bheap σA -∗ heap_mapsto_st ls l b -∗ ⌜σA !! l = Some (ls, b)⌝.
  Proof.
    iIntros "H● H◯". iDestruct (bown_valid_2 with "H● H◯") as %Hv.
    iPureIntro.
    apply gmap_view_both_dfrac_valid_discrete_total in Hv as (av' & _ & _ & Hav' & _ & Hincl).
    apply lookup_fmap_Some in Hav' as [v' [<- Hv']].
    apply (to_agree_included_L (A:=leibnizO bval)) in Hincl. by rewrite Hincl.
  Qed.

  Lemma heap_mapsto_st_update σA l ls b ls' b' :
    bheap σA -∗ heap_mapsto_st ls l b ==∗
      ⌜σA !! l = Some (ls, b)⌝ ∗
      bheap (<[l := (ls', b')]> σA) ∗ heap_mapsto_st ls' l b'.
  Proof.
    iIntros "H● H◯". iDestruct (heap_mapsto_st_lookup with "H● H◯") as %Hl.
    iSplitR; [done|]. rewrite /bheap /heap_mapsto_st.
    iAssert (own heap_bytes_name
      ((gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) (to_agree <$> σA) ⋅
        gmap_view_frag (V:=agreeR (leibnizO bval)) l (DfracOwn 1) (to_agree (ls, b)), ε) : memR))
      with "[H● H◯]" as "H"; [rewrite bown_op; iFrame|].
    iMod (bown_update _
      (gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) (to_agree <$> <[l := (ls', b')]> σA) ⋅
        gmap_view_frag (V:=agreeR (leibnizO bval)) l (DfracOwn 1) (to_agree (ls', b'))) with "H") as "H";
      [rewrite fmap_insert; apply: gmap_view_replace; done|].
    rewrite bown_op. iDestruct "H" as "[$ $]". done.
  Qed.

  Lemma heap_bytes_alloc_vs σA l b :
    σA !! l = None →
    bheap σA ==∗ bheap (<[l := (RSt 0, b)]> σA) ∗ heap_mapsto_st (RSt 0) l b.
  Proof.
    iIntros (Hl) "H●". rewrite /bheap /heap_mapsto_st.
    iMod (bown_update _
      (gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) (to_agree <$> <[l := (RSt 0, b)]> σA) ⋅
        gmap_view_frag (V:=agreeR (leibnizO bval)) l (DfracOwn 1) (to_agree (RSt 0, b))) with "H●") as "H".
    { rewrite fmap_insert. apply: gmap_view_alloc; [|done|done]. rewrite lookup_fmap Hl. done. }
    rewrite bown_op. iDestruct "H" as "[$ $]". done.
  Qed.

  Lemma heap_bytes_dealloc_vs σA l b :
    bheap σA -∗ heap_mapsto_st (RSt 0) l b ==∗
    ⌜σA !! l = Some (RSt 0, b)⌝ ∗ bheap (delete l σA).
  Proof.
    iIntros "H● H◯". iDestruct (heap_mapsto_st_lookup with "H● H◯") as %Hl.
    iSplitR; [done|]. rewrite /bheap /heap_mapsto_st.
    iAssert (own heap_bytes_name
      ((gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) (to_agree <$> σA) ⋅
        gmap_view_frag (V:=agreeR (leibnizO bval)) l (DfracOwn 1) (to_agree (RSt 0, b)), ε) : memR))
      with "[H● H◯]" as "H"; [rewrite bown_op; iFrame|].
    iApply (bown_update with "H"). rewrite fmap_delete. apply: gmap_view_delete.
  Qed.

  Lemma alter_insert_Some {A} (m : gmap thin_ptr A) l (f : A → A) x :
    m !! l = Some x → alter f l m = <[l := f x]> m.
  Proof.
    intros Hl. apply map_eq. intros l'. destruct (decide (l = l')) as [<-|].
    - by rewrite lookup_alter lookup_insert Hl.
    - by rewrite lookup_alter_ne // lookup_insert_ne.
  Qed.

  (** ** Ranges *)

  (** Set the lock states of the [bs] at [l] to [st], and their bytes to [bs]. *)
  Fixpoint mem_set (st : lock_state) (l : thin_ptr) (bs : list abyte) (σ : state') : state' :=
    match bs with
    | [] => σ
    | b :: bs => <[l:=(st, b)]>(mem_set st (l +ₗ 1) bs σ)
    end.

  Lemma mem_set_write l bs σ : mem_set (RSt 0) l bs σ = mem_write l bs σ.
  Proof. revert l. induction bs as [|b bs IH]; intros l; [done|]. by rewrite /= IH. Qed.

  Lemma lookup_mem_set_out st l bs σ l' :
    (∀ i : nat, (i < length bs)%nat → l' ≠ l +ₗ i) → mem_set st l bs σ !! l' = σ !! l'.
  Proof.
    revert l. induction bs as [|b bs IH]; intros l Hl'; simpl; [done|].
    rewrite lookup_insert_ne; last first.
    { intros ->. apply (Hl' 0%nat); [simpl; lia|]. by rewrite shift_thin_ptr_0. }
    apply IH. intros i ?. rewrite -shift_thin_ptr_S. apply Hl'. simpl. lia.
  Qed.

  Lemma mem_set_alter f st l bs σ :
    mem_range (.= st) σ l bs → mem_alter f l (length bs) σ = mem_set (f st) l bs σ.
  Proof.
    revert l. induction bs as [|b bs IH]; intros l; [done|]. intros [(ls & Hl & ->) Hr].
    rewrite /= IH // (alter_insert_Some _ _ _ (st, b)) //.
    rewrite lookup_mem_set_out //. intros i Hi. apply shift_thin_ptr_ne_S.
  Qed.

  Lemma heap_st_vec_lookup σA st l bs :
    bheap σA -∗ heap_mapsto_st_vec st l bs -∗ ⌜mem_range (.= st) σA l bs⌝.
  Proof.
    iInduction bs as [|b bs] "IH" forall (l); iIntros "H● Hbs"; [done|].
    rewrite heap_mapsto_st_vec_cons. iDestruct "Hbs" as "[Hb Hbs]".
    iDestruct (heap_mapsto_st_lookup with "H● Hb") as %Hl.
    iDestruct ("IH" with "H● Hbs") as %Hr. iPureIntro. split; [|done]. by eexists.
  Qed.

  Lemma heap_st_vec_set σA st st' l bs bs' :
    length bs' = length bs →
    bheap σA -∗ heap_mapsto_st_vec st l bs ==∗
      ⌜mem_range (.= st) σA l bs⌝ ∗ bheap (mem_set st' l bs' σA) ∗ heap_mapsto_st_vec st' l bs'.
  Proof.
    iIntros (Hlen) "H● Hbs". iDestruct (heap_st_vec_lookup with "H● Hbs") as %Hr.
    iSplitR; [done|]. clear Hr.
    iInduction bs as [|b bs] "IH" forall (l bs' Hlen); destruct bs' as [|b' bs']; try done.
    { by iFrame. }
    rewrite !heap_mapsto_st_vec_cons. iDestruct "Hbs" as "[Hb Hbs]".
    iMod ("IH" $! _ bs' with "[] H● Hbs") as "[H● $]"; [by simplify_eq/=|].
    iMod (heap_mapsto_st_update _ _ _ _ st' b' with "H● Hb") as "(_ & $ & $)". done.
  Qed.

  (** A change of the byte heap that keeps its domain (and the function heap). *)
  Lemma heap_freeable_rel_dom (σ : state) σA' b' hF :
    (∀ l, is_Some (σ.(st_mem) !! l) ↔ is_Some (σA' !! l)) →
    heap_freeable_rel σ hF → heap_freeable_rel (State σA' b' σ.(st_fns) σ.(st_align)) hF.
  Proof.
    intros Hdom [Hdisj [REL [Hfns [[Hval [Hcont Hext]] [Hal Hbase]]]]]. split_and!; simpl.
    - intros b1 b2 i. rewrite -!Hdom. apply Hdisj.
    - intros blk qs Hqs. destruct (REL blk qs Hqs) as [? REL'].
      split; [done|]. intros i. by rewrite -Hdom.
    - intros b a f Hb. destruct (Hfns b a f Hb) as (? & ? & Hnb & Hna & Hd).
      split_and!; simpl; [done|done| | |done].
      + intros i. apply eq_None_not_Some. rewrite -Hdom Hnb. by intros [].
      + intros b'' i. rewrite -Hdom. apply Hna.
    - split_and!; [intros l; rewrite -Hdom; apply Hval|intros b i j k; rewrite -!Hdom; apply Hcont
        |intros b i j; rewrite -!Hdom; apply Hext].
    - split; [done|]. intros b a z i Hbz. rewrite -!Hdom. by apply (Hbase b a z i Hbz).
  Qed.

  Lemma is_Some_mem_write' (σ : state') l bs l' :
    (∀ i : nat, (i < length bs)%nat → is_Some (σ !! (l +ₗ i))) →
    is_Some (mem_write l bs σ !! l') ↔ is_Some (σ !! l').
  Proof.
    intros Hbs. destruct (thin_ptr_range_dec l (length bs) l') as [[i [Hi ->]]|Hout].
    - destruct (lookup_lt_is_Some_2 bs i) as [b' Hb']; [lia|].
      rewrite (lookup_mem_write_in _ _ _ _ b') //. split; [intros _; by apply Hbs|eauto].
    - by rewrite lookup_mem_write_out.
  Qed.

  Lemma is_Some_mem_write P (σ : state') l bs0 bs l' :
    mem_range P σ l bs0 → length bs = length bs0 →
    is_Some (mem_write l bs σ !! l') ↔ is_Some (σ !! l').
  Proof.
    intros Hbs Hlen. destruct (thin_ptr_range_dec l (length bs0) l') as [[i [Hi ->]]|Hout].
    - destruct (mem_range_lookup_1 _ _ _ _ i Hbs Hi) as (ls & b & Hl & _).
      destruct (lookup_lt_is_Some_2 bs i) as [b' Hb']; [lia|].
      rewrite (lookup_mem_write_in _ _ _ _ b') //; rewrite Hl; split; eauto.
    - rewrite lookup_mem_write_out //. by rewrite Hlen.
  Qed.

  Lemma mem_alter_mem_write f l bs σB :
    mem_write l bs (mem_alter f l (length bs) σB) = mem_write l bs σB.
  Proof.
    apply map_eq. intros l'. destruct (thin_ptr_range_dec l (length bs) l') as [[i [Hi ->]]|Hout].
    - destruct (lookup_lt_is_Some_2 bs i) as [b Hb]; [lia|].
      by rewrite !(lookup_mem_write_in _ _ _ _ b).
    - by rewrite !lookup_mem_write_out // lookup_mem_alter_out.
  Qed.
End bytes.

(** * The bank of guarded reads *)
Section bank_pure.
  Implicit Types (R : gmap nat (thin_ptr * list abyte)) (σA σB : state') (i : nat)
    (e : thin_ptr * list abyte) (bs : list abyte).

  Lemma adj_ls_0 ls : adj_ls 0 ls = ls.
  Proof. destruct ls; by rewrite /= ?Nat.add_0_r. Qed.

  Lemma bcnt_insert R i e l' :
    R !! i = None →
    bcnt (<[i:=e]> R) l' = ((if decide (in_rng e.1 (length e.2) l') then 1 else 0) + bcnt R l')%nat.
  Proof.
    intros Hi. rewrite /bcnt map_filter_insert /=. case_decide.
    - rewrite map_size_insert_None //. apply map_lookup_filter_None_2. by left.
    - by rewrite delete_notin.
  Qed.

  Lemma bcnt_delete R i e l' :
    R !! i = Some e →
    bcnt R l' = ((if decide (in_rng e.1 (length e.2) l') then 1 else 0) + bcnt (delete i R) l')%nat.
  Proof.
    intros Hi. rewrite -{1}(insert_delete R i e) //. apply bcnt_insert. apply lookup_delete.
  Qed.

  Lemma bcnt_0 R l' : (∀ i e, R !! i = Some e → ¬ in_rng e.1 (length e.2) l') → bcnt R l' = 0%nat.
  Proof.
    intros H. rewrite /bcnt. apply map_size_empty_iff, map_filter_empty_iff.
    intros i e Hi. by apply (H i e).
  Qed.

  Lemma bank_disj_bcnt R l n (j : nat) : bank_disj R l n → (j < n)%nat → bcnt R (l +ₗ j) = 0%nat.
  Proof. intros H Hj. apply bcnt_0. intros i e Hi. by apply (H i e). Qed.

  Lemma bank_wf_bcnt R σA l : bank_wf R σA → σA !! l = None → bcnt R l = 0%nat.
  Proof.
    intros Hwf Hl. apply bcnt_0. intros i e Hi (j & Hj & ->).
    destruct (mem_range_lookup_1 _ _ _ _ j (Hwf i e Hi) Hj) as (? & ? & Hl' & _).
    by rewrite Hl' in Hl.
  Qed.

  (** ** Ranges of [σB] from ranges of [σA] *)
  Lemma bank_rel_reading R σA σB l bs :
    bank_rel R σA σB → mem_range is_reading σA l bs → mem_range is_reading σB l bs.
  Proof.
    rewrite !mem_range_lookup. intros Hr H i b Hb. destruct (H i b Hb) as (ls & Hl & [n ->]).
    rewrite Hr Hl /=. eexists. split; [done|]. by eexists.
  Qed.

  Lemma bank_rel_reading_S R σA σB l bs :
    bank_rel R σA σB → mem_range is_reading_S σA l bs → mem_range is_reading_S σB l bs.
  Proof.
    rewrite !mem_range_lookup. intros Hr H i b Hb. destruct (H i b Hb) as (ls & Hl & [n ->]).
    rewrite Hr Hl /=. eexists. split; [done|]. by eexists.
  Qed.

  Lemma bank_rel_disj P R σA σB l bs :
    bank_rel R σA σB → bank_disj R l (length bs) →
    mem_range P σA l bs → mem_range P σB l bs.
  Proof.
    rewrite !mem_range_lookup. intros Hr Hd H i b Hb. destruct (H i b Hb) as (ls & Hl & HP).
    rewrite Hr Hl /= (bank_disj_bcnt _ _ _ i Hd); [|by eapply lookup_lt_Some].
    rewrite adj_ls_0. eauto.
  Qed.

  (** ** Updates *)
  Lemma bank_rel_mem_alter Q f R σA σB l bs :
    (∀ c ls, Q ls → f (adj_ls c ls) = adj_ls c (f ls)) →
    bank_rel R σA σB → mem_range Q σA l bs →
    bank_rel R (mem_alter f l (length bs) σA) (mem_alter f l (length bs) σB).
  Proof.
    intros Hf Hr HQ l'. destruct (thin_ptr_range_dec l (length bs) l') as [[i [Hi ->]]|Hout].
    - rewrite !lookup_mem_alter_in // Hr.
      destruct (mem_range_lookup_1 _ _ _ _ i HQ Hi) as (ls & b & Hl & HQl & _).
      rewrite Hl /= Hf //.
    - by rewrite !lookup_mem_alter_out.
  Qed.

  Lemma bank_rel_mem_alter_inc R σA σB l n :
    bank_rel R σA σB → bank_rel R (mem_alter ls_inc l n σA) (mem_alter ls_inc l n σB).
  Proof.
    intros Hr l'. destruct (thin_ptr_range_dec l n l') as [[i [Hi ->]]|Hout].
    - rewrite !lookup_mem_alter_in // Hr. destruct (σA !! (l +ₗ i)) as [[[]]|]; done.
    - by rewrite !lookup_mem_alter_out.
  Qed.

  Lemma bank_rel_mem_alter_wst R σA σB l n :
    bank_rel R σA σB →
    bank_rel R (mem_alter (λ _, WSt) l n σA) (mem_alter (λ _, WSt) l n σB).
  Proof.
    intros Hr l'. destruct (thin_ptr_range_dec l n l') as [[i [Hi ->]]|Hout].
    - rewrite !lookup_mem_alter_in // Hr. destruct (σA !! (l +ₗ i)) as [[[]]|]; done.
    - by rewrite !lookup_mem_alter_out.
  Qed.

  Lemma bank_rel_mem_alter_dec R σA σB l bs :
    bank_rel R σA σB → mem_range is_reading_S σA l bs →
    bank_rel R (mem_alter ls_dec l (length bs) σA) (mem_alter ls_dec l (length bs) σB).
  Proof.
    intros. eapply bank_rel_mem_alter; [|done..]. intros c ls [n ->]. done.
  Qed.

  Lemma bank_rel_mem_write R σA σB l bs bs' :
    length bs' = length bs →
    bank_rel R σA σB → bank_disj R l (length bs) →
    bank_rel R (mem_write l bs' σA) (mem_write l bs' σB).
  Proof.
    intros Hlen Hr Hd l'. destruct (thin_ptr_range_dec l (length bs) l') as [[i [Hi ->]]|Hout].
    - destruct (lookup_lt_is_Some_2 bs' i) as [b' Hb']; [lia|].
      rewrite !(lookup_mem_write_in _ _ _ _ b') // (bank_disj_bcnt _ _ _ i Hd) //.
    - rewrite !lookup_mem_write_out ?Hlen //.
  Qed.

  Lemma bank_rel_insert R σA σB l p :
    bank_rel R σA σB → bcnt R l = 0%nat → bank_rel R (<[l:=p]> σA) (<[l:=p]> σB).
  Proof.
    intros Hr H0 l'. destruct (decide (l = l')) as [<-|].
    - rewrite !lookup_insert /= H0 adj_ls_0. by destruct p.
    - rewrite !lookup_insert_ne //.
  Qed.

  Lemma bank_rel_delete R σA σB l :
    bank_rel R σA σB → bank_rel R (delete l σA) (delete l σB).
  Proof.
    intros Hr l'. destruct (decide (l = l')) as [<-|].
    - by rewrite !lookup_delete.
    - rewrite !lookup_delete_ne //.
  Qed.

  Lemma bank_rel_lookup_None R σA σB l : bank_rel R σA σB → σB !! l = None → σA !! l = None.
  Proof. intros Hr. rewrite Hr. by destruct (σA !! l). Qed.

  Lemma bank_rel_add R σA σB i l bs :
    bank_rel R σA σB → R !! i = None → mem_range is_reading σA l bs →
    bank_rel (<[i:=(l, bs)]> R) σA (mem_alter ls_inc l (length bs) σB).
  Proof.
    intros Hr Hi Hrd l'. rewrite (bcnt_insert _ _ _ _ Hi) /=.
    destruct (thin_ptr_range_dec l (length bs) l') as [[j [Hj ->]]|Hout].
    - rewrite decide_True; [|by exists j].
      destruct (mem_range_lookup_1 _ _ _ _ j Hrd Hj) as (ls & b & Hl & [n ->] & _).
      rewrite lookup_mem_alter_in // Hr Hl /=. do 3 f_equal. lia.
    - rewrite decide_False; [|intros (j & ? & ?); by eapply Hout].
      by rewrite lookup_mem_alter_out.
  Qed.

  Lemma bank_rel_remove R σA σB i l bs :
    bank_rel R σA σB → R !! i = Some (l, bs) → mem_range is_reading σA l bs →
    bank_rel (delete i R) σA (mem_alter ls_dec l (length bs) σB).
  Proof.
    intros Hr Hi Hrd l'. move: (Hr l'). rewrite (bcnt_delete _ _ _ l' Hi) /=. intros Hrl.
    destruct (thin_ptr_range_dec l (length bs) l') as [[j [Hj ->]]|Hout].
    - rewrite decide_True in Hrl; [|by exists j].
      destruct (mem_range_lookup_1 _ _ _ _ j Hrd Hj) as (ls & b & Hl & [n ->] & _).
      rewrite lookup_mem_alter_in // Hrl Hl /=. do 3 f_equal. lia.
    - rewrite decide_False in Hrl; [|intros (j & ? & ?); by eapply Hout].
      by rewrite lookup_mem_alter_out.
  Qed.

  (** ** Well-formedness *)
  Lemma bank_wf_mem_alter f R σA l n :
    (∀ ls, is_reading ls → is_reading (f ls)) →
    bank_wf R σA → bank_wf R (mem_alter f l n σA).
  Proof.
    intros Hf Hwf i e Hi. move: (Hwf i e Hi). rewrite !mem_range_lookup. intros H j b Hb.
    destruct (H j b Hb) as (ls & Hl & Hrd). destruct (thin_ptr_range_dec l n (e.1 +ₗ j)) as [[k [Hk Heq]]|Hout].
    - rewrite Heq lookup_mem_alter_in // -Heq Hl /=. eauto.
    - rewrite lookup_mem_alter_out //. eauto.
  Qed.

  Lemma bank_wf_mem_alter_disj f R σA l n :
    bank_disj R l n → bank_wf R σA → bank_wf R (mem_alter f l n σA).
  Proof.
    intros Hd Hwf i e Hi. move: (Hwf i e Hi). rewrite !mem_range_lookup. intros H j b Hb.
    destruct (H j b Hb) as (ls & Hl & Hrd). rewrite lookup_mem_alter_out //.
    - eauto.
    - intros k Hk Heq. apply (Hd i e Hi k Hk). exists j. split; [by eapply lookup_lt_Some|done].
  Qed.

  Lemma bank_wf_mem_write R σA l bs :
    bank_disj R l (length bs) → bank_wf R σA → bank_wf R (mem_write l bs σA).
  Proof.
    intros Hd Hwf i e Hi. move: (Hwf i e Hi). rewrite !mem_range_lookup. intros H j b Hb.
    destruct (H j b Hb) as (ls & Hl & Hrd). rewrite lookup_mem_write_out //.
    - eauto.
    - intros k Hk Heq. apply (Hd i e Hi k Hk). exists j. split; [by eapply lookup_lt_Some|done].
  Qed.

  Lemma bank_wf_insert R σA l p : σA !! l = None → bank_wf R σA → bank_wf R (<[l:=p]> σA).
  Proof.
    intros Hl Hwf i e Hi. move: (Hwf i e Hi). rewrite !mem_range_lookup. intros H j b Hb.
    destruct (H j b Hb) as (ls & Hl' & Hrd). rewrite lookup_insert_ne; [eauto|].
    intros ->. by rewrite Hl in Hl'.
  Qed.

  Lemma bank_wf_delete R σA l :
    bank_disj R l 1 → bank_wf R σA → bank_wf R (delete l σA).
  Proof.
    intros Hd Hwf i e Hi. move: (Hwf i e Hi). rewrite !mem_range_lookup. intros H j b Hb.
    destruct (H j b Hb) as (ls & Hl' & Hrd). rewrite lookup_delete_ne; [eauto|].
    intros Heq. apply (Hd i e Hi 0%nat); [lia|]. rewrite shift_thin_ptr_0 Heq.
    exists j. split; [by eapply lookup_lt_Some|done].
  Qed.

  Lemma bank_wf_add R σA i l bs :
    mem_range is_reading σA l bs → bank_wf R σA → bank_wf (<[i:=(l, bs)]> R) σA.
  Proof.
    intros Hrd Hwf i' e. destruct (decide (i = i')) as [<-|].
    - rewrite lookup_insert. by intros [= <-].
    - rewrite lookup_insert_ne //. apply Hwf.
  Qed.

  Lemma bank_wf_remove R σA i : bank_wf R σA → bank_wf (delete i R) σA.
  Proof.
    intros Hwf i' e. destruct (decide (i = i')) as [<-|].
    - by rewrite lookup_delete.
    - rewrite lookup_delete_ne //. apply Hwf.
  Qed.

  Lemma bank_disj_tail R l b bs :
    bank_disj R l (length (b :: bs)) → bank_disj R (l +ₗ 1) (length bs).
  Proof.
    intros H i e Hi j Hj. rewrite -shift_thin_ptr_S. apply (H i e Hi (S j)). simpl. lia.
  Qed.

  Lemma bank_disj_head R l b bs : bank_disj R l (length (b :: bs)) → bank_disj R l 1.
  Proof. intros H i e Hi j Hj. apply (H i e Hi j). simpl. lia. Qed.
End bank_pure.

Section bank.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Implicit Types (σA σB : state') (bs : list abyte).
  Implicit Types M : gmap nat ((thin_ptr * list abyte) * iProp Σ).

  (** An entry of the bank does not overlap the bytes owned by a writer. *)
  Lemma bbank_entry_disj E e st l bs :
    ↑naN ⊆ E →
    bbank_entry e -∗ heap_mapsto_st_vec st l bs ={E}=∗
      ⌜∀ j : nat, (j < length bs)%nat → ¬ in_rng e.1.1 (length e.1.2) (l +ₗ j)⌝ ∗
      bbank_entry e ∗ heap_mapsto_st_vec st l bs.
  Proof.
    iIntros (?) "Entry Hbs".
    destruct (decide (Exists (λ j : nat, in_rng e.1.1 (length e.1.2) (l +ₗ j)) (seq 0 (length bs))))
      as [Hex|Hnex]; last first.
    { iModIntro. iFrame. iPureIntro. intros j Hj Hin. apply Hnex.
      apply Exists_exists. exists j. split; [apply elem_of_seq; lia|done]. }
    apply Exists_exists in Hex as (j & Hj%elem_of_seq & (k & Hk & Heq)).
    iDestruct "Entry" as "(G & %P & %d & £ & #Guard & #HP)".
    iMod (guards_open_later with "Guard G") as "Open"; [done|].
    iMod (lc_fupd_elim_laterN with "£ Open") as ">[P _]".
    iDestruct ("HP" with "P") as (bvs Hlen') "Pt".
    destruct (lookup_lt_is_Some_2 bvs k) as [bv Hbv]; [lia|].
    destruct (lookup_lt_is_Some_2 bs j) as [b Hb]; [lia|].
    iDestruct (big_sepL_lookup with "Pt") as "Pt"; [done|].
    iDestruct (big_sepL_lookup with "Hbs") as "Hbs"; [done|].
    iEval (rewrite -Heq) in "Pt".
    by iDestruct (heap_mapsto_st_ne with "Hbs Pt") as %?.
  Qed.

  Lemma bbank_disj E M st l bs :
    ↑naN ⊆ E →
    ([∗ map] e ∈ M, bbank_entry e) -∗ heap_mapsto_st_vec st l bs ={E}=∗
      ⌜bank_disj (fst <$> M) l (length bs)⌝ ∗
      ([∗ map] e ∈ M, bbank_entry e) ∗ heap_mapsto_st_vec st l bs.
  Proof.
    iIntros (?). iInduction M as [|i e M Hi] "IH" using map_ind; iIntros "Entries Hbs".
    { iFrame. iPureIntro. intros i e. by rewrite fmap_empty lookup_empty. }
    rewrite big_sepM_insert //. iDestruct "Entries" as "[Entry Entries]".
    iMod (bbank_entry_disj with "Entry Hbs") as "(%H1 & Entry & Hbs)"; [done|].
    iMod ("IH" with "Entries Hbs") as "(%H2 & Entries & $)". iFrame. iPureIntro.
    intros i' e'. rewrite fmap_insert. destruct (decide (i = i')) as [<-|].
    - rewrite lookup_insert. intros [= <-]. apply H1.
    - rewrite lookup_insert_ne //. apply H2.
  Qed.

  (** ** The ghost state of the byte region *)
  Lemma bytes_ctx_empty : bheap ∅ -∗ bbank_auth ∅ -∗ bytes_ctx ∅.
  Proof.
    iIntros "H● Hbank". iExists ∅, ∅. rewrite big_sepM_empty. iFrame "H● Hbank".
    iSplit. { iPureIntro. intros l. by rewrite fmap_empty !lookup_empty. }
    iPureIntro. intros i e. by rewrite fmap_empty lookup_empty.
  Qed.

  Lemma bytes_ctx_lookup σB l bs :
    bytes_ctx σB -∗ l ↦b bs -∗ ⌜mem_range is_reading σB l bs⌝.
  Proof.
    rewrite heap_mapsto_bytes_stw.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs _]".
    iDestruct (heap_st_vec_lookup with "H● Hbs") as %Hrd. iPureIntro.
    eapply bank_rel_reading; [done|]. eapply mem_range_impl; [|done]. intros ? ->. by eexists.
  Qed.

  Lemma bytes_ctx_lookup_reading σB l bs :
    bytes_ctx σB -∗ heap_mapsto_stw (RSt 1) l bs -∗ ⌜mem_range is_reading_S σB l bs⌝.
  Proof.
    rewrite /heap_mapsto_stw.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs _]".
    iDestruct (heap_st_vec_lookup with "H● Hbs") as %Hrd. iPureIntro.
    eapply bank_rel_reading_S; [done|]. eapply mem_range_impl; [|done]. intros ? ->. by eexists.
  Qed.

  Lemma bytes_ctx_lookup_1 E σB st l bs :
    ↑naN ⊆ E →
    bytes_ctx σB -∗ heap_mapsto_stw st l bs ={E}=∗
      ⌜mem_range (.= st) σB l bs⌝ ∗ bytes_ctx σB ∗ heap_mapsto_stw st l bs.
  Proof.
    rewrite /heap_mapsto_stw.
    iIntros (?) "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iDestruct (heap_st_vec_lookup with "H● Hbs") as %Hrd.
    iMod (bbank_disj with "Entries Hbs") as "(%Hd & Entries & $)"; [done|].
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_disj|]. iExists σA, M. by iFrame.
  Qed.

  Lemma bytes_ctx_read_begin σB l bs :
    bytes_ctx σB -∗ l ↦b bs ==∗
      ⌜mem_range is_reading σB l bs⌝ ∗
      bytes_ctx (mem_alter ls_inc l (length bs) σB) ∗ heap_mapsto_stw (RSt 1) l bs.
  Proof.
    rewrite heap_mapsto_bytes_stw /heap_mapsto_stw.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iMod (heap_st_vec_set _ _ (RSt 1) _ _ bs with "H● Hbs") as "(%Hrd & H● & $)"; [done|].
    have Hrd' : mem_range is_reading σA l bs.
    { eapply mem_range_impl; [|done]. intros ? ->. by eexists. }
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_reading|]. iExists _, M. iFrame. iPureIntro.
    rewrite -(mem_set_alter ls_inc (RSt 0)) //. split.
    - by apply bank_rel_mem_alter_inc.
    - apply bank_wf_mem_alter; [|done]. intros ? [n ->]. by eexists.
  Qed.

  Lemma bytes_ctx_read_end σB l bs :
    bytes_ctx σB -∗ heap_mapsto_stw (RSt 1) l bs ==∗
      ⌜mem_range is_reading_S σB l bs⌝ ∗
      bytes_ctx (mem_alter ls_dec l (length bs) σB) ∗ l ↦b bs.
  Proof.
    rewrite heap_mapsto_bytes_stw /heap_mapsto_stw.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iMod (heap_st_vec_set _ _ (RSt 0) _ _ bs with "H● Hbs") as "(%Hrd & H● & $)"; [done|].
    have Hrd' : mem_range is_reading_S σA l bs.
    { eapply mem_range_impl; [|done]. intros ? ->. by eexists. }
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_reading_S|]. iExists _, M. iFrame. iPureIntro.
    rewrite -(mem_set_alter ls_dec (RSt 1)) //. split.
    - by apply bank_rel_mem_alter_dec.
    - apply bank_wf_mem_alter; [|done]. intros ? [n ->]. by eexists.
  Qed.

  Lemma bytes_ctx_write_begin E σB l bs :
    ↑naN ⊆ E →
    bytes_ctx σB -∗ l ↦b bs ={E}=∗
      ⌜mem_range (.= RSt 0) σB l bs⌝ ∗
      bytes_ctx (mem_alter (λ _, WSt) l (length bs) σB) ∗ heap_mapsto_stw WSt l bs.
  Proof.
    rewrite heap_mapsto_bytes_stw /heap_mapsto_stw.
    iIntros (?) "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iMod (bbank_disj with "Entries Hbs") as "(%Hd & Entries & Hbs)"; [done|].
    iMod (heap_st_vec_set _ _ WSt _ _ bs with "H● Hbs") as "(%Hrd & H● & $)"; [done|].
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_disj|]. iExists _, M. iFrame. iPureIntro.
    rewrite -(mem_set_alter (λ _, WSt) (RSt 0)) //. split.
    - by apply bank_rel_mem_alter_wst.
    - by apply bank_wf_mem_alter_disj.
  Qed.

  Lemma bytes_ctx_write_end E σB l bs bs' :
    ↑naN ⊆ E → length bs' = length bs →
    bytes_ctx σB -∗ heap_mapsto_stw WSt l bs ={E}=∗
      ⌜mem_range (.= WSt) σB l bs⌝ ∗ bytes_ctx (mem_write l bs' σB) ∗ l ↦b bs'.
  Proof.
    intros ? Hlen. rewrite heap_mapsto_bytes_stw /heap_mapsto_stw (heap_wit_length l bs' bs) //.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iMod (bbank_disj with "Entries Hbs") as "(%Hd & Entries & Hbs)"; [done|].
    iMod (heap_st_vec_set _ _ (RSt 0) _ _ bs' with "H● Hbs") as "(%Hrd & H● & $)"; [done|].
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_disj|]. iExists _, M. iFrame.
    iPureIntro. rewrite mem_set_write. split.
    - by apply (bank_rel_mem_write _ _ _ _ bs).
    - apply bank_wf_mem_write; [by rewrite Hlen|done].
  Qed.

  Lemma bytes_ctx_write E σB l bs bs' :
    ↑naN ⊆ E → length bs' = length bs →
    bytes_ctx σB -∗ l ↦b bs ={E}=∗
      ⌜mem_range (.= RSt 0) σB l bs⌝ ∗ bytes_ctx (mem_write l bs' σB) ∗ l ↦b bs'.
  Proof.
    intros ? Hlen. rewrite !heap_mapsto_bytes_stw /heap_mapsto_stw (heap_wit_length l bs' bs) //.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) [Hbs $]".
    iMod (bbank_disj with "Entries Hbs") as "(%Hd & Entries & Hbs)"; [done|].
    iMod (heap_st_vec_set _ _ (RSt 0) _ _ bs' with "H● Hbs") as "(%Hrd & H● & $)"; [done|].
    iModIntro. iSplit; [iPureIntro; by eapply bank_rel_disj|]. iExists _, M. iFrame.
    iPureIntro. rewrite mem_set_write. split.
    - by apply (bank_rel_mem_write _ _ _ _ bs).
    - apply bank_wf_mem_write; [by rewrite Hlen|done].
  Qed.

  Lemma bytes_ctx_alloc σB l b :
    σB !! l = None →
    bytes_ctx σB ==∗ bytes_ctx (<[l:=(RSt 0, b)]> σB) ∗ heap_mapsto_st (RSt 0) l b.
  Proof.
    iIntros (Hl) "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries)".
    have HlA := bank_rel_lookup_None _ _ _ _ Hr Hl.
    iMod (heap_bytes_alloc_vs _ _ b with "H●") as "[H● $]"; [done|].
    iModIntro. iExists _, M. iFrame. iPureIntro. split.
    - apply bank_rel_insert; [done|]. by eapply bank_wf_bcnt.
    - by apply bank_wf_insert.
  Qed.

  Lemma bytes_ctx_dealloc E σB l b :
    ↑naN ⊆ E →
    bytes_ctx σB -∗ heap_mapsto_st (RSt 0) l b ={E}=∗
      ⌜σB !! l = Some (RSt 0, b)⌝ ∗ bytes_ctx (delete l σB).
  Proof.
    iIntros (?) "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) Hb".
    iAssert (heap_mapsto_st_vec (RSt 0) l [b]) with "[Hb]" as "Hb".
    { rewrite /heap_mapsto_st_vec /= shift_thin_ptr_0. by iFrame. }
    iMod (bbank_disj with "Entries Hb") as "(%Hd & Entries & Hb)"; [done|].
    rewrite /heap_mapsto_st_vec /= shift_thin_ptr_0. iDestruct "Hb" as "[Hb _]".
    iMod (heap_bytes_dealloc_vs with "H● Hb") as "[%HlA H●]". iModIntro.
    iSplit.
    { iPureIntro. have H0 := bank_disj_bcnt _ _ _ 0%nat Hd ltac:(simpl; lia).
      rewrite shift_thin_ptr_0_nat in H0. by rewrite Hr HlA /= H0. }
    iExists _, M. iFrame. iPureIntro. split.
    - by apply bank_rel_delete.
    - by apply bank_wf_delete.
  Qed.

  (** ** Guarded reads *)
  Lemma bytes_ctx_read_begin_guarded E σB l (Φ : list abyte → Prop) n G P d :
    ↑naN ⊆ E → (∀ bs, Φ bs → length bs = n) →
    £(2*d) -∗ (G &&{↑naN; d}&&> P) -∗
    □ (P -∗ ∃ bs, ⌜Φ bs⌝ ∗ l ↦b bs ∗ (l ↦b bs -∗ P)) -∗ G -∗ bytes_ctx σB ={E}=∗
      ∃ i bs, ⌜Φ bs⌝ ∗ ⌜mem_range is_reading σB l bs⌝ ∗
      bytes_ctx (mem_alter ls_inc l n σB) ∗ bread_tok i l bs G.
  Proof.
    iIntros (? HΦ) "[£1 £2] #Guard #HP G (%σA & %M & %Hr & %Hwf & H● & Hbank & Entries)".
    replace (d + 0)%nat with d by lia.
    iMod (guards_open_later with "Guard G") as "Open"; [done|].
    iMod (lc_fupd_elim_laterN with "£1 Open") as ">[P Back]".
    iDestruct ("HP" with "P") as (bs HΦbs) "[Pt Ret]".
    iEval (rewrite heap_mapsto_bytes_stw /heap_mapsto_stw) in "Pt".
    iDestruct "Pt" as "[Pt #Hw]".
    iDestruct (heap_st_vec_lookup with "H● Pt") as %Hrd0.
    have Hrd : mem_range is_reading σA l bs.
    { eapply mem_range_impl; [|done]. intros ? ->. by eexists. }
    iAssert (l ↦b bs)%I with "[Pt]" as "Pt".
    { rewrite heap_mapsto_bytes_stw /heap_mapsto_stw. iFrame "Pt Hw". }
    iMod ("Back" with "(Ret Pt)") as "G".
    have Hn := HΦ _ HΦbs. subst n.
    set i := fresh (dom M).
    have Hi : M !! i = None by apply not_elem_of_dom, is_fresh.
    iMod (own_update _ _ (gmap_view_auth (DfracOwn 1)
        ((λ e, to_agree (bbank_elt e.1 e.2)) <$> <[i := ((l, bs), G)]> M) ⋅
      gmap_view_frag i (DfracOwn 1) (to_agree (bbank_elt (l, bs) G))) with "Hbank")
      as "[Hbank Tok]".
    { rewrite fmap_insert. apply gmap_view_alloc; [|done..]. by rewrite lookup_fmap Hi. }
    iModIntro. iExists i, bs. iFrame "Tok". iSplit; [done|].
    iSplit; [iPureIntro; by eapply bank_rel_reading|].
    iExists σA, (<[i := ((l, bs), G)]> M). iFrame "H● Hbank". iSplit.
    { iPureIntro. rewrite fmap_insert. apply bank_rel_add; [done| |done].
      by rewrite lookup_fmap Hi. }
    iSplit. { iPureIntro. rewrite fmap_insert. by apply bank_wf_add. }
    rewrite big_sepM_insert //. iFrame "Entries G". iExists P, d. iFrame "£2 Guard".
    iIntros "!> P". iDestruct ("HP" with "P") as (bs' Hbs') "[Pt _]".
    iExists ((λ b, (RSt 0, b)) <$> bs'). iSplit.
    { iPureIntro. by rewrite length_fmap (HΦ _ Hbs'). }
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw /heap_mapsto_st_vec
      big_sepL_fmap.
    iDestruct "Pt" as "[$ _]".
  Qed.

  Lemma bytes_ctx_read_end_guarded σB i l bs G :
    bytes_ctx σB -∗ bread_tok i l bs G ==∗
      ⌜mem_range is_reading_S σB l bs⌝ ∗
      bytes_ctx (mem_alter ls_dec l (length bs) σB) ∗ ▷ G.
  Proof.
    iIntros "(%σA & %M & %Hr & %Hwf & H● & Hbank & Entries) Tok".
    iDestruct (own_valid_2 with "Hbank Tok") as "#Hv".
    rewrite gmap_view_both_validI lookup_fmap. iDestruct "Hv" as "(_ & _ & Hv)".
    destruct (M !! i) as [[[l' bs'] G']|] eqn:Hi; last first.
    { rewrite option_equivI. done. }
    rewrite option_equivI /= agree_equivI prod_equivI /=.
    iDestruct "Hv" as "[%Heq Heq]". simplify_eq.
    have Hi' : (fst <$> M) !! i = Some (l, bs) by rewrite lookup_fmap Hi.
    have Hrd := Hwf i _ Hi'.
    iMod (own_update_2 with "Hbank Tok") as "Hbank"; [apply gmap_view_delete|].
    rewrite big_sepM_delete //. iDestruct "Entries" as "[[G _] Entries]".
    iModIntro. iSplit.
    { iPureIntro. rewrite mem_range_lookup. intros j b Hb.
      destruct (mem_range_lookup_1 _ _ _ _ j Hrd) as (ls & b' & Hl & [n ->] & Hb');
        [by eapply lookup_lt_Some|].
      rewrite Hb in Hb'. simplify_eq. rewrite Hr Hl /=.
      rewrite (bcnt_delete _ _ _ _ Hi') /= decide_True; [|exists j; split; [by eapply lookup_lt_Some|done]].
      eexists. split; [done|]. exists (n + bcnt (delete i (fst <$> M)) (l +ₗ j))%nat.
      f_equal. lia. }
    iSplitR "G Heq".
    - iExists σA, (delete i M). rewrite /bbank_auth -fmap_delete. iFrame. iPureIntro. split.
      + rewrite fmap_delete. by eapply bank_rel_remove.
      + rewrite fmap_delete. by apply bank_wf_remove.
    - rewrite later_equivI. iNext. by iRewrite "Heq" in "G".
  Qed.
End bank.


Section bytes_ctx.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Context `{!na_invG Σ}.
  Context `{!alc_logicG Σ}.
  Implicit Types bs : list abyte.

  (** ** Allocation and deallocation in the byte region *)
  Lemma heap_alloc_bytes_vs (σ : state') l n :
    (∀ m : Z, σ !! (l +ₗ m) = None) →
    heap_maps_ctx σ ==∗
      heap_maps_ctx (init_mem l n σ) ∗ heap_mapsto_st_vec (RSt 0) l (replicate n Uninit).
  Proof.
    revert l. induction n as [|n IH]; iIntros (l Hfresh) "σ".
    { iFrame. iModIntro. by rewrite /heap_mapsto_st_vec /=. }
    iMod (IH (l +ₗ 1) with "σ") as "[σ Hl]".
    { intros m. rewrite shift_thin_ptr_assoc. apply Hfresh. }
    have Hfr : init_mem (l +ₗ 1) n σ !! l = None.
    { rewrite lookup_init_mem_ne /=; last lia. rewrite -(shift_thin_ptr_0 l). apply Hfresh. }
    iMod (bytes_ctx_alloc _ _ Uninit with "σ") as "[σ Hb]"; [done|].
    iModIntro. change (replicate (S n) Uninit) with (Uninit :: replicate n Uninit).
    rewrite heap_mapsto_st_vec_cons. iFrame.
  Qed.

  Lemma heap_alloc_bytes (σ: state) l n al :
    0 < n → int_in_range isize n → ptr_valid_range l (Z.to_nat n) →
    (∀ m, σ.(st_mem) !! (l +ₗ m) = None) → addr_free σ.(st_mem) l.2 (Z.to_nat n) →
    σ.(st_fns) !! l.1 = None → fn_addrs_free σ l.2 (Z.to_nat n) →
    σ.(st_align) !! l.1 = None →
    heap_ctx σ ==∗
      heap_ctx (State (init_mem l (Z.to_nat n) σ.(st_mem)) σ.(st_lock) σ.(st_fns)
        (<[l.1 := al]> σ.(st_align))) ∗ †l…(Z.to_nat n) ∗ alloc_align l al ∗
      l ↦b replicate (Z.to_nat n) Uninit.
  Proof.
    intros ? Hn ????? Hnal; iDestruct 1 as (hF) "(Hvalσ & HhF & %REL & ato & Hfns & Hal)".
    have Hnone : hF.2 !! l.1 = None.
    { destruct REL as (_ & _ & _ & _ & [Hal _]). by rewrite -Hal lookup_fmap fmap_None in Hnal. }
    iMod (ghost_map_insert_persist l.1 (al, l.2) with "Hal") as "[Hal #Htok]"; [done|].
    assert (Z.to_nat n ≠ O). { rewrite -(Nat2Z.id 0)=>/Z2Nat.inj. lia. }
    iMod (heap_alloc_bytes_vs _ _ (Z.to_nat n) with "[$Hvalσ]") as "[Hvalσ Hmapsto]"; first done.
    iMod (own_update _ (● hF.1) with "HhF") as "[HhF Hfreeable]".
    { apply auth_update_alloc,
        (alloc_singleton_local_update _ (l.1) (1%Qp, inter (l.2) (Z.to_nat n))).
      - eauto using heap_freeable_rel_None.
      - split; first done. apply inter_valid. }
    iModIntro. iSplitL "Hvalσ HhF ato Hfns Hal".
    { iExists (_, _). iFrame. iPureIntro.
      apply (heap_freeable_rel_init_mem l hF (Z.to_nat n) al σ); [done|by rewrite Z2Nat.id; [|lia]|done..]. }
    rewrite heap_freeable_eq /heap_freeable_def heap_mapsto_bytes_stw /heap_mapsto_stw //.
    iFrame. iSplit; [by iExists l.2|]. destruct (Z.to_nat n); [done|].
    rewrite /heap_wit /thin_ptr_in_alloc. iExists al, l.2. iFrame "Htok". iPureIntro. lia.
  Qed.

  (** Two allocated bytes at the same address are at the same location: the blocks are
      disjoint. *)
  Lemma heap_ctx_addr_ne σ l1 l2 ab1 ab2 :
    heap_ctx σ -∗ l1 ↦b [ab1] -∗ l2 ↦b [ab2] -∗ ⌜l1.2 = l2.2 → l1 = l2⌝.
  Proof.
    iDestruct 1 as (hF) "(HB & _ & %REL & _)". iIntros "H1 H2".
    iDestruct (bytes_ctx_lookup with "HB H1") as %[[? [H1 _]] _].
    iDestruct (bytes_ctx_lookup with "HB H2") as %[[? [H2 _]] _].
    iPureIntro. destruct l1 as [b1 a1], l2 as [b2 a2]; simpl in *. intros <-. f_equal.
    destruct REL as [Hdisj _]. by eapply (Hdisj _ _ a1); [rewrite H1|rewrite H2].
  Qed.

  (** The alignment of an allocation is that of the state. *)
  Lemma heap_align_lookup σ l a : heap_ctx σ -∗ alloc_align l a -∗ ⌜σ.(st_align) !! l.1 = Some a⌝.
  Proof.
    iDestruct 1 as (hF) "(_ & _ & %REL & _ & _ & Hal)". iIntros "(%z & Ha)".
    iDestruct (ghost_map_lookup with "Hal Ha") as %Hl. iPureIntro.
    destruct REL as (_ & _ & _ & _ & [<- _]). by rewrite lookup_fmap Hl.
  Qed.

  (** The bytes between a location in its allocation and a live byte after it are live. *)
  Lemma heap_ctx_offset_alive σ l (n : Z) ab :
    0 ≤ n → heap_ctx σ -∗ thin_ptr_in_alloc l -∗ (l +ₗ n) ↦b [ab] -∗
      ⌜∀ i, 0 ≤ i ≤ n → is_Some (σ.(st_mem) !! (l +ₗ i))⌝.
  Proof.
    iIntros (?). iDestruct 1 as (hF) "(HB & _ & %REL & _ & _ & Hal)".
    iIntros "(%a & %z & Ha & %Hz) H".
    iDestruct (ghost_map_lookup with "Hal Ha") as %Hl.
    iDestruct (bytes_ctx_lookup with "HB H") as %[[? [Hn _]] _].
    iPureIntro. destruct REL as (_ & _ & _ & (_ & Hcont & _) & [_ Hbase]). intros i ?.
    have Hn' : is_Some (σ.(st_mem) !! (l.1, l.2 + n)) by rewrite /shift_thin_ptr in Hn; rewrite Hn.
    destruct (Hbase _ _ _ _ Hl Hn') as [_ Hz'].
    rewrite /shift_thin_ptr. apply (Hcont _ z (l.2 + n)); [done|done|lia].
  Qed.

  (** The live bytes of a block span at most [isize::MAX] addresses ([mem_blocks_ok]). *)
  Lemma heap_ctx_block_isize σ b i j :
    is_Some (σ.(st_mem) !! (b, i)) → is_Some (σ.(st_mem) !! (b, j)) → i ≤ j →
    heap_ctx σ -∗ ⌜int_in_range isize (j - i + 1)⌝.
  Proof.
    iIntros (Hi Hj Hij). iDestruct 1 as (hF) "(_ & _ & %REL & _)". iPureIntro.
    destruct REL as (_ & _ & _ & (_ & _ & Hext) & _). by apply (Hext b).
  Qed.

  (** [n] live bytes at [l] are dereferenceable, and [n] is at most [isize::MAX]. *)
  Lemma heap_ctx_deref σ l (n : nat) :
    (∀ i, 0 ≤ i < n → thin_ptr_alive σ (l +ₗ i)) →
    heap_ctx σ -∗ ⌜int_in_range isize (Z.of_nat n) ∧ dereferenceable σ l n⌝.
  Proof.
    iIntros (Ha) "σ". destruct n as [|n].
    { iPureIntro. split; [apply int_in_range_isize_small; lia|intros ??; lia]. }
    iDestruct (heap_ctx_block_isize σ l.1 l.2 (l.2 + n) with "σ") as %Hr.
    - have H0 := Ha 0 ltac:(lia). by rewrite shift_thin_ptr_0 in H0; destruct l.
    - have H1 := Ha n ltac:(lia). by rewrite /shift_thin_ptr in H1.
    - lia.
    - iPureIntro. split; [|done]. by replace (Z.of_nat (S n)) with (l.2 + n - l.2 + 1) by lia.
  Qed.

  (** Owned bytes are live. *)
  Lemma heap_ctx_bytes_alive σ l bs :
    heap_ctx σ -∗ l ↦b bs -∗ ⌜∀ i, 0 ≤ i < length bs → thin_ptr_alive σ (l +ₗ i)⌝.
  Proof.
    iDestruct 1 as (hF) "(HB & _)". iIntros "Hbs".
    iDestruct (bytes_ctx_lookup with "HB Hbs") as %Hr. iPureIntro.
    clear -Hr. revert l Hr. induction bs as [|b bs IH]; intros l Hr i Hi; simpl in *; [lia|].
    destruct Hr as [[ls [Hl _]] Hr].
    destruct (decide (i = 0)) as [->|]; [rewrite shift_thin_ptr_0; by eexists|].
    replace i with (1 + (i - 1)) by lia. rewrite -shift_thin_ptr_assoc. apply IH; [done|lia].
  Qed.

  (** An allocated byte is at a valid address ([mem_blocks_ok]). *)
  Lemma heap_ctx_ptr_valid σ l ab : heap_ctx σ -∗ l ↦b [ab] -∗ ⌜ptr_valid l⌝.
  Proof.
    iDestruct 1 as (hF) "(HB & _ & %REL & _)". iIntros "H".
    iDestruct (bytes_ctx_lookup with "HB H") as %[[? [H _]] _].
    iPureIntro. destruct REL as (_ & _ & _ & [Hval _] & _). apply Hval. rewrite H. by eexists.
  Qed.

  Lemma heap_free_bytes_vs (σ : state') l bs E :
    ↑naN ⊆ E →
    heap_maps_ctx σ -∗ l ↦b bs ={E}=∗ heap_maps_ctx (free_mem l (length bs) σ).
  Proof.
    iIntros (?). iInduction bs as [|b bs] "IH" forall (l); iIntros "σ Hbs"; [by iFrame|].
    rewrite heap_mapsto_bytes_cons. iDestruct "Hbs" as "[Hb Hbs]".
    iMod ("IH" with "σ Hbs") as "σ".
    rewrite heap_mapsto_bytes_eq /heap_mapsto_bytes_def /heap_mapsto_stw /heap_mapsto_st_vec /=
      shift_thin_ptr_0.
    iDestruct "Hb" as "[[Hb _] _]".
    iMod (bytes_ctx_dealloc with "σ Hb") as "[%Hl σ]"; [done|].
    by iFrame.
  Qed.

  Lemma heap_free_bytes σ l bs (n : Z) E :
    ↑naN ⊆ E → n = length bs →
    heap_ctx σ -∗ l ↦b bs -∗ †l…(length bs)
    ={E}=∗ ⌜0 < n⌝ ∗ ⌜∀ m, is_Some (σ.(st_mem) !! (l +ₗ m)) ↔ (0 ≤ m < n)⌝ ∗
        heap_ctx (free_mem l (Z.to_nat n) $σ σ).
  Proof.
    iDestruct 1 as (hF) "(Hvalσ & HhF & REL & ato)"; iDestruct "REL" as %REL.
    iIntros "Hmt Hf". rewrite heap_freeable_eq /heap_freeable_def.
    iDestruct (own_valid_2 with "HhF Hf") as % [Hl Hv]%auth_both_valid_discrete.
    move: Hl=> /singleton_included_l [[q qs] [/leibniz_equiv_iff Hl Hq]].
    apply (Some_included_exclusive _ _) in Hq as [=<-<-]%leibniz_equiv; last first.
    { move: (Hv (l.1)). rewrite Hl. by intros [??]. }
    assert (bs ≠ []).
    { intros ->. by destruct (proj1 (proj2 REL) (l.1) (1%Qp, ∅)) as [[] ?]. }
    assert (0 < n) by (subst n; by destruct bs).
    iMod (heap_free_bytes_vs with "Hvalσ Hmt") as "Hvalσ"; [done|].
    iMod (own_update_2 with "HhF Hf") as "HhF".
    { apply auth_update_dealloc, (delete_singleton_local_update _ _ _). }
    iModIntro; subst. repeat iSplit;  eauto using heap_freeable_is_Some.
    iExists (delete l.1 hF.1, hF.2). subst. rewrite Nat2Z.id. iFrame.
    eauto using heap_freeable_rel_free_mem.
  Qed.


  (** A (fractional) freeable permission shows that its bytes are live. *)
  Lemma heap_freeable_alive σ q l (n : nat) i :
    0 ≤ i < n → heap_ctx σ -∗ †{q}l…n -∗ ⌜is_Some (σ.(st_mem) !! (l +ₗ i))⌝.
  Proof.
    iIntros (Hi). iDestruct 1 as (hF) "(_ & HhF & %REL & _)".
    iIntros "Hf". rewrite heap_freeable_eq /heap_freeable_def.
    iDestruct (own_valid_2 with "HhF Hf") as % [Hl _]%auth_both_valid_discrete.
    iPureIntro. move: Hl=> /singleton_included_l [[q' s] [/leibniz_equiv_iff Hl Hq]].
    apply Some_pair_included in Hq as [_ Hs]. rewrite !Some_included_total in Hs. simpl.
    destruct (proj1 (proj2 REL) (l.1) (q', s) Hl) as [_ Hiff]. rewrite /shift_thin_ptr Hiff.
    apply (is_Some_included (inter l.2 n !! (l.2 + i))).
    - move: Hs. rewrite lookup_included. auto.
    - rewrite inter_lookup_Some; [done|lia].
  Qed.
End bytes_ctx.

(** * The function heap

The function heap [st_fns] maps the block of a function allocation to its address and its
closure ([FnAllocS]), and the block of a vtable to its address and the vtable ([VtableAllocS]). Its
entries never change, so the points-to [l ↦ᶠ f] and [l ↦ᵛᵗ vtable] are persistent: discarded
fragments of the ghost map [heap_fns_name]. *)
Section fn_heap.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Context `{!na_invG Σ}.
  Context `{!alc_logicG Σ}.

  (** The function allocation at [l] (its block and its address) has the closure [f]. *)
  Definition fn_mapsto (l : thin_ptr) (f : val) : iProp Σ := l.1 ↪[heap_fns_name]□ (l.2, FEFn f).
  (** The vtable at [l] (its block and its address) is [vtable]. *)
  Definition vtable_mapsto (l : thin_ptr) (vtable : vtable) : iProp Σ := l.1 ↪[heap_fns_name]□ (l.2, FEVtable vtable).

  Global Instance fn_mapsto_persistent l f : Persistent (fn_mapsto l f).
  Proof. apply _. Qed.
  Global Instance fn_mapsto_timeless l f : Timeless (fn_mapsto l f).
  Proof. apply _. Qed.
  Global Instance vtable_mapsto_persistent l vtable : Persistent (vtable_mapsto l vtable).
  Proof. apply _. Qed.
  Global Instance vtable_mapsto_timeless l vtable : Timeless (vtable_mapsto l vtable).
  Proof. apply _. Qed.
End fn_heap.

Notation "l ↦ᶠ f" := (fn_mapsto l f) (at level 20) : bi_scope.
Notation "l ↦ᵛᵗ vtable" := (vtable_mapsto l vtable) (at level 20) : bi_scope.

Section fn_heap_lemmas.
  Context `{!heapGS Σ}.
  Context `{!invGS Σ}.
  Context `{!na_invG Σ}.
  Context `{!alc_logicG Σ}.

  (** A new entry [fe] of the function heap, in an unused block, at an address available
      for functions. *)
  Lemma heap_fe_alloc σ b a fe :
    block_unused σ b → fn_addr_ok σ a →
    heap_ctx σ ==∗
      heap_ctx (State σ.(st_mem) σ.(st_lock) (<[b := (a, fe)]> σ.(st_fns)) σ.(st_align)) ∗
      b ↪[heap_fns_name]□ (a, fe).
  Proof.
    intros (Hb & Hbm & Hbf) (Hav & Ham & Haf).
    iDestruct 1 as (hF) "(HB & HhF & %REL & ato & Hfns & Hal)".
    iMod (ghost_map_insert_persist b (a, fe) with "Hfns") as "[Hfns Hf]"; [done|].
    iModIntro. iFrame "Hf". iExists hF. iFrame. iPureIntro.
    destruct REL as (Hdisj & REL & Hfns & Hblk & Hallocs). split_and!; [done|done| |done|done]. simpl.
    intros b0 a0 f0. rewrite lookup_insert_Some. intros [[<- [= <- <-]]|[Hne Hb0]].
    - split_and!; [done|done|done|by intros b' i ?%Ham|].
      intros b' a' f'. rewrite lookup_insert_Some. intros [[<- _]|[Hne' Hb']] Heq; [done|].
      exfalso. by apply (Haf b' a' f' Hb').
    - destruct (Hfns b0 a0 f0 Hb0) as (? & ? & ? & ? & Hd). split_and!; [done..|].
      intros b' a' f'. rewrite lookup_insert_Some. intros [[<- [= <- _]]|[Hne' Hb']] Heq.
      + exfalso. by apply (Haf b0 a0 f0 Hb0).
      + by eapply Hd.
  Qed.

  (** A new function allocation of [f], in an unused block, at an address available for
      functions. *)
  Lemma heap_fn_alloc σ b a f :
    block_unused σ b → fn_addr_ok σ a →
    heap_ctx σ ==∗
      heap_ctx (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEFn f)]> σ.(st_fns)) σ.(st_align)) ∗ (b, a) ↦ᶠ f.
  Proof. apply heap_fe_alloc. Qed.

  (** A new vtable [vtable], in an unused block, at an address available for functions. *)
  Lemma heap_vtable_alloc σ b a vtable :
    block_unused σ b → fn_addr_ok σ a →
    heap_ctx σ ==∗
      heap_ctx (State σ.(st_mem) σ.(st_lock) (<[b := (a, FEVtable vtable)]> σ.(st_fns)) σ.(st_align)) ∗ (b, a) ↦ᵛᵗ vtable.
  Proof. apply heap_fe_alloc. Qed.

  Lemma heap_fe_lookup σ b e :
    heap_ctx σ -∗ b ↪[heap_fns_name]□ e -∗ ⌜σ.(st_fns) !! b = Some e⌝.
  Proof.
    iDestruct 1 as (hF) "(_ & _ & _ & _ & Hfns & _)". iIntros "Hf".
    iApply (ghost_map_lookup with "Hfns Hf").
  Qed.

  Lemma heap_fn_lookup σ l f :
    heap_ctx σ -∗ l ↦ᶠ f -∗ ⌜σ.(st_fns) !! l.1 = Some (l.2, FEFn f)⌝.
  Proof. apply heap_fe_lookup. Qed.

  Lemma heap_vtable_lookup σ l vtable :
    heap_ctx σ -∗ l ↦ᵛᵗ vtable -∗ ⌜vtable_lookup σ l = Some vtable⌝.
  Proof.
    iIntros "Hσ Hv". iDestruct (heap_fe_lookup with "Hσ Hv") as %Hl. iPureIntro.
    by rewrite /vtable_lookup Hl decide_True.
  Qed.

  (** The address of an entry of the function heap is valid. *)
  Lemma heap_fe_valid σ b a e :
    heap_ctx σ -∗ b ↪[heap_fns_name]□ (a, e) -∗ ⌜ptr_valid (b, a)⌝.
  Proof.
    iIntros "Hσ Hf". iDestruct (heap_fe_lookup with "Hσ Hf") as %Hl.
    iDestruct "Hσ" as (hF) "(_ & _ & %REL & _)". iPureIntro.
    destruct REL as (_ & _ & Hfns & _). by destruct (Hfns _ _ _ Hl) as (_ & Hv & _).
  Qed.

  (** A function address is valid. *)
  Lemma heap_fn_valid σ l f : heap_ctx σ -∗ l ↦ᶠ f -∗ ⌜ptr_valid l⌝.
  Proof. destruct l. apply heap_fe_valid. Qed.

  (** A vtable address is valid. *)
  Lemma heap_vtable_valid σ l vtable : heap_ctx σ -∗ l ↦ᵛᵗ vtable -∗ ⌜ptr_valid l⌝.
  Proof. destruct l. apply heap_fe_valid. Qed.

  (** Two entries of the function heap at the same address are the same allocation. *)
  Lemma heap_fe_addr_ne σ (l1 l2 : thin_ptr) e1 e2 :
    heap_ctx σ -∗ l1.1 ↪[heap_fns_name]□ (l1.2, e1) -∗ l2.1 ↪[heap_fns_name]□ (l2.2, e2) -∗
      ⌜l1.2 = l2.2 → l1 = l2 ∧ e1 = e2⌝.
  Proof.
    iIntros "Hσ Hf1 Hf2". iDestruct (heap_fe_lookup with "Hσ Hf1") as %H1.
    iDestruct (heap_fe_lookup with "Hσ Hf2") as %H2.
    iDestruct "Hσ" as (hF) "(_ & _ & %REL & _)". iPureIntro. intros Ha.
    destruct REL as (_ & _ & Hfns & _). destruct (Hfns _ _ _ H1) as (_ & _ & _ & _ & Hd).
    have Hb := Hd _ _ _ H2 Ha. destruct l1 as [b1 a1], l2 as [b2 a2]; simpl in *. subst.
    rewrite H1 in H2. by simplify_eq.
  Qed.

  (** Two functions at the same address are the same allocation. *)
  Lemma heap_fn_addr_ne σ l1 l2 f1 f2 :
    heap_ctx σ -∗ l1 ↦ᶠ f1 -∗ l2 ↦ᶠ f2 -∗ ⌜l1.2 = l2.2 → l1 = l2 ∧ f1 = f2⌝.
  Proof.
    iIntros "Hσ Hf1 Hf2". iDestruct (heap_fe_addr_ne with "Hσ Hf1 Hf2") as %H. iPureIntro.
    intros Ha. by destruct (H Ha) as [-> [= ->]].
  Qed.

  (** A function address is not the address of an allocated byte. *)
  Lemma heap_fn_data_ne σ l1 l2 f b :
    heap_ctx σ -∗ l1 ↦ᶠ f -∗ l2 ↦b [b] -∗ ⌜l1.2 ≠ l2.2⌝.
  Proof.
    iIntros "Hσ Hf Hb". iDestruct (heap_fn_lookup with "Hσ Hf") as %H1.
    iDestruct "Hσ" as (hF) "(HB & _ & %REL & _)".
    iDestruct (bytes_ctx_lookup with "HB Hb") as %[[? [H2 _]] _]. iPureIntro.
    destruct REL as (_ & _ & Hfns & _). destruct (Hfns _ _ _ H1) as (_ & _ & _ & Hna & _).
    intros Heq. apply (Hna l2.1 l2.2); [|done]. rewrite -surjective_pairing H2. by eexists.
  Qed.
End fn_heap_lemmas.
