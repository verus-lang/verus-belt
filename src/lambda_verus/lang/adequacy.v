Require Import guarding.internal.na_invariants_fork.
From iris.program_logic Require Export adequacy weakestpre.
From iris.algebra.lib Require Import mono_nat.
From iris.algebra Require Import numbers.
From iris.algebra.lib Require Import gmap_view.
From lrust.lang Require Export heap.
From lrust.lang Require Import proofmode notation.
From Coq Require Import Classical_Prop.
From lrust.util Require Import adequacy_util atomic_lock_counter.
Set Default Proof Using "Type".

Class lrustGpreS Σ := HeapGpreS {
  #[global] lrustGpreS_iris :: invGpreS Σ;
  #[global] lrustGpreS_heap :: inG Σ memR;
  #[global] lrustGpreS_heap_freeable :: inG Σ (authR heap_freeableUR);
  #[global] lrustGpreS_heap_bbank :: inG Σ (gmap_viewR nat (agreeR (prodO
    (leibnizO (thin_ptr * list abyte)) (laterO (iPropO Σ)))));
  #[global] lrustGpreS_heap_na_inv :: na_invG Σ;
  #[global] lrustGpreS_atomic_lock_ctr :: alc_logicG Σ;
  #[global] lrustGpreS_time :: timePreG Σ;
  #[global] lrustGpreS_fns :: ghost_mapG Σ minirust.block (Z * fn_entry);
  #[global] lrustGpreS_align :: ghost_mapG Σ minirust.block (nat * Z)
}.

Definition lrustΣ : gFunctors :=
  #[invΣ; timeΣ;
    GFunctor memR;
    GFunctor (constRF (authR heap_freeableUR));
    GFunctor (gmap_viewRF nat (agreeRF (prodOF (leibnizO (thin_ptr * list abyte)) (laterOF idOF))));
    alc_logicΣ;
    na_invΣ;
    ghost_mapΣ minirust.block (Z * fn_entry); ghost_mapΣ minirust.block (nat * Z)
    ].
Global Instance subG_heapPreG {Σ} : subG lrustΣ Σ → lrustGpreS Σ.
Proof. solve_inG. Qed.

Definition lrust_adequacy Σ `{!lrustGpreS Σ} e φ k :
  (∀ `{!lrustGS Σ}, £k -∗ time_ctx -∗ WP e {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck e (State ∅ false ∅ ∅) (λ v _, φ v).
Proof.
  intros Hwp. apply adequate_alt. intros t2 σ2 [n [κs ?]]%erased_steps_nsteps.
  (* use a variant that lets us start at step 1 with some later credits *)
  eapply (adequacy_util.wp_strong_adequacy Σ _); [|done]=>?.
  iMod (own_alloc ((gmap_view_auth (V:=agreeR (leibnizO bval)) (DfracOwn 1) ∅, ε) : memR))
    as (bγ) "Hbγ"; first by split; [apply gmap_view_auth_valid|].
  iMod (ghost_map_alloc_empty (K:=minirust.block) (V:=Z * fn_entry)) as (nγ) "Hnγ".
  iMod (ghost_map_alloc_empty (K:=minirust.block) (V:=nat * Z)) as (aγ) "Haγ".
  iMod (own_alloc (● (∅ : heap_freeableUR))) as (fγ) "Hfγ";
    first by apply auth_auth_valid.
  iMod (own_alloc (gmap_view_auth (V:=agreeR (prodO (leibnizO (thin_ptr * list abyte))
    (laterO (iPropO Σ)))) (DfracOwn 1) ∅)) as (kγ) "Hkγ";
    first by apply gmap_view_auth_valid.
  iIntros "H£". iDestruct "H£" as "[H£1 H£2]".
  iMod (time_init with "H£1") as (Htime) "[TIME Htime]"; [done|].
  iMod (na_alloc) as (atomic_poolname) "pool".
  iMod (atomic_lock_ctr_alloc) as (atomic_lock_ctr_name) "ctr".
  set (Hheap := HeapGS _ _ _ _ bγ kγ fγ atomic_poolname atomic_lock_ctr_name _ nγ _ aγ).
  iModIntro. iExists _, [_], _, _. simpl.
  iDestruct (Hwp (LRustGS _ _ _ _ Hheap Htime) with "H£2 TIME") as "$".
  iSplitL. { iDestruct (@bytes_ctx_empty _ Hheap _ with "Hbγ [Hkγ]") as "HB".
    { by rewrite /bbank_auth fmap_empty. } iFrame "Htime".
    iExists (∅, ∅). iFrame "Hfγ HB".
    iSplit; [iPureIntro; apply heap_freeable_rel_empty|]. iFrame. }
  iIntros ([|e' [|]]? -> ??) "//".
  iIntros "[??] [?_] _". iApply fupd_mask_weaken; [|iIntros "_ !>"]; [done|].
  iSplit; [|done]. iIntros (v2 t2'' [= -> <-]). by rewrite to_of_val.
Qed.

(** ** The machine: MiniRust's [Abort] stops it

    A configuration is aborted if one of its threads is at [Abort] (in an evaluation
    context). The machine steps as the thread pool, except from an aborted configuration,
    which is final: aborting is an end of the run without UB, as termination (all threads
    values), and unlike divergence (an infinite run). *)
Definition aborted_cfg (t : list lang.expr) : Prop := ∃ K, fill K Abort ∈ t.

Definition machine_step (ρ1 ρ2 : cfg lrust_lang) : Prop :=
  ¬ aborted_cfg ρ1.1 ∧ erased_step ρ1 ρ2.

Lemma rtc_machine_step_erased ρ1 ρ2 : rtc machine_step ρ1 ρ2 → rtc erased_step ρ1 ρ2.
Proof. apply rtc_subrel. by intros ?? [_ ?]. Qed.

(** A configuration whose threads are values or reducible has ended (all threads are values),
    is aborted, or takes a machine step. *)
Lemma machine_progress (t : list lang.expr) σ :
  (∀ e, e ∈ t → is_Some (to_val e) ∨ reducible e σ) →
  (∀ e, e ∈ t → is_Some (to_val e)) ∨ aborted_cfg t ∨ ∃ ρ, machine_step (t, σ) ρ.
Proof.
  intros Ht. destruct (Classical_Prop.classic (aborted_cfg t)) as [|Hab]; [by right; left|].
  destruct (decide (Forall (λ e, is_Some (to_val e)) t)) as [Hv|Hv].
  { left. by apply Forall_forall. }
  right; right. apply not_Forall_Exists, Exists_exists in Hv as (e & Hin & Hnv); [|apply _].
  destruct (Ht e Hin) as [|(κ & e' & σ' & efs & Hst)]; [done|].
  apply elem_of_list_split in Hin as (t1 & t2 & ->).
  eexists. split; [done|]. eexists. by eapply step_atomic.
Qed.
