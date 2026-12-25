From lrust.typing Require Export type.
From lrust.typing Require Import unit bytes_layout struct.
From guarding Require Import guard.
Set Default Proof Using "Type".

Open Scope nat.

Section uninit.
  Context `{!typeG Σ}.

  (** Uninitialized memory of the layout metadata [lm] ([MaybeUninit<T>] for a [T] of
      metadata [lm], [uninit_meta]; for an unsized [T], its value is the length of the
      slice or the metadata of the trait object). It owns the vtable of the metadata of a
      trait object ([syn_vtable_own]), and nothing else. *)
  Program Definition uninit (lm: wf_ulm) : type (uninit_lmₛ lm) := {|
    ty_lfts := [];
    ty_E := [];
    ty_gho_own x _ _ _ := syn_vtable_own x;
    ty_gho_res x _ _ _ := syn_vtable_own x;
    ty_gho_pers x _ _ _ := syn_vtable_own x;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr := default_shr (λ x _ _ _, syn_vtable_own x);
  |}%I.
  Next Obligation. intros. iIntros "#$". by iIntros. Qed.
  Next Obligation. intros. by iIntros "$". Qed.
  Next Obligation. intros. by iIntros "$". Qed.
  Solve All Obligations with try solve_default_shr.
  Next Obligation. intros. by iIntros "$". Qed.
  Next Obligation. intros. by iIntros "$". Qed.
  Next Obligation. intros. by iIntros "$". Qed.
  Next Obligation.
    intros lm E x d g tid G σ fv v ? Hfv Hag. iIntros "_ _ $ $ $ !>".
    iApply laterN_except_0_pure_intro.
    destruct lm as [[sm| | | |] ?]; simpl in *; try by destruct v.
    simplify_eq. apply (fv_agree_check _ _ (VTuple []) _ Hag). apply check_value_triv. by right.
  Qed.

  (** The ownership of uninitialized memory of a layout that is not the one of a trait object
      is trivial. *)
  Lemma uninit_vtable_own_nodyn (lm: wf_ulm) (x: ~~(uninit_lmₛ lm)) :
    lm_kind (`lm) ≠ MKVtable → syn_vtable_own x ⊣⊢ True.
  Proof.
    intros Hk. rewrite /syn_vtable_own. change (syn_vtables x) with (pm_vtables (syn_pmeta x)).
    have : pm_kind (syn_pmeta x) ≠ MKVtable by rewrite syn_kind_pmeta.
    destruct (syn_pmeta x); [done|done|done].
  Qed.

  Lemma uninit_shr_nodyn (lm: wf_ulm) κ x d g tid :
    lm_kind (`lm) ≠ MKVtable → ⊢ (uninit lm).(ty_shr) κ x d g tid.
  Proof.
    intros Hk. rewrite /= /default_shr. iExists d, g. iSplit; [done|].
    rewrite uninit_vtable_own_nodyn //. iApply guards_true.
  Qed.
End uninit.

(** [n] uninitialized bytes aligned to [a] ([uninit_align] if [a] is not a power of two
    dividing [n]). *)
Notation uninit_sz n a := (uninit (ulm_sz n a)).
Notation "↯{ a } n" := (uninit_sz n a)
  (at level 10, a at level 200, n at level 9, format "↯{ a }  n") : lrust_type_scope.
Notation "↯ n" := (uninit_sz n 1) (at level 10, n at level 9) : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance uninit_copy n a : Copy (↯{a} n).
  Proof.
    split; [apply _|apply _|intros; by apply copy_shr_default].
  Qed.

  Global Instance uninit_send lm : Send (uninit lm).
  Proof. done. Qed.
  
  Global Instance uninit_sync lm : Sync (uninit lm).
  Proof. apply sync_default; [done|]. split => //=. Qed.

  Lemma uninit_resolve lm E L : resolve E L (uninit lm) (const (const True)).
  Proof. apply resolve_just. Qed.

  Global Instance uninit_res_own lm : ResOwn (uninit lm).
  Proof. done. Qed.

  (** ** Splitting uninitialized bytes into a struct of two *)

  (** The struct of [↯{a} m] and [↯{a} n], with no padding, aligned to [a]. *)
  Definition uninit_pair_layout (m n a: nat) : struct_layout := SL [0; m] (m + n) a.

  Lemma uninit_pair_lay m n a :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    struct_lay (uninit_pair_layout m n a) (syn_mty <$> [uninitₛ m a; uninitₛ n a]) =
    uninit_pair_layout m n a.
  Proof.
    intros Ha Hm Hn. apply struct_lay_wf_eq. split; [done|].
    rewrite /sl_mty /uninit_pair_layout /= !uninit_align_eq //.
    constructor.
    - intros i j o1 m1 o2 m2 Hij H1 H2.
      destruct i as [|[|i]], j as [|[|j]]; simplify_eq/=; lia.
    - repeat constructor; simpl; lia.
    - do 2 (constructor; [simpl; by apply mty_wf_tuple_nil|]). constructor.
    - split_and!; [done|by apply Nat.divide_add_r|].
      repeat constructor; simpl; [apply Nat.divide_0_r|apply Nat.divide_refl|done|apply Nat.divide_refl].
  Qed.

  Program Definition uninit_join_structₛ {m n a} :
      structₛ (uninit_pair_layout m n a) [uninitₛ m a; uninitₛ n a] →ₛ uninitₛ (m + n) a := {|
    syn_type_morphism_fn := const ();
    syn_type_morphism_proph_fn := const ();
  |}.
  Next Obligation. done. Qed.
  Next Obligation. by intros ??? [[] [[] []]]. Qed.

  Program Definition uninit_split_structₛ {m n a} :
      uninitₛ (m + n) a →ₛ structₛ (uninit_pair_layout m n a) [uninitₛ m a; uninitₛ n a] := {|
    syn_type_morphism_fn := const -[(); ()];
    syn_type_morphism_proph_fn := const -[(); ()];
  |}.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.

  Lemma uninit_pair_mty m n a :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    syn_mty (structₛ (uninit_pair_layout m n a) [uninitₛ m a; uninitₛ n a]) =
    MTuple [(0%nat, MTuple [] m a); (m, MTuple [] n a)] (m + n) a.
  Proof.
    intros. by rewrite /= /struct_mty uninit_pair_lay // /sl_mty /= !uninit_align_eq.
  Qed.

  Lemma syn_bincl_uninit_split_struct {m n a} :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    syn_bincl (uninit_split_structₛ (m:=m) (n:=n) (a:=a)).
  Proof.
    intros Ha Hm Hn. have Hmn : Nat.divide a (m + n) by apply Nat.divide_add_r.
    split; [by rewrite syn_bsize_struct /struct_size uninit_pair_lay|].
    split; last first.
    { split; [|split].
      - intros x R fbs fv fv' _ Hx Hx'. simpl in Hx. simplify_eq.
        rewrite uninit_pair_mty //. simpl in Hx'. by simplify_eq.
      - rewrite /syn_align syn_mty_struct uninit_pair_lay //= uninit_align_eq //.
      - intros offset it. simpl. match goal with |- context [zip ?os _] => generalize os end.
        intros [|o1 [|o2 [|o3 os]]]; simpl; repeat case_decide; done. }
    intros x R fbs. cbn [syn_type_morphism_fn uninit_split_structₛ].
    rewrite syn_fbytes_struct syn_fbytes_uninit /struct_size /struct_fields /struct_offsets
      uninit_pair_lay //=.
    rewrite !syn_tfbytes_iff; [|by right..].
    rewrite !syn_fbytes_uninit /list_slice !length_take !length_drop.
    change (syn_bsize (uninitₛ m a)) with m. change (syn_bsize (uninitₛ n a)) with n.
    rewrite drop_0 Nat.sub_0_r. split.
    - intros [Hl [bs ->]]. rewrite length_fmap in Hl. split_and!.
      + by rewrite length_fmap.
      + intros i fb Hi _. apply list_lookup_fmap_Some in Hi as (b & Ha' & Hb).
        simplify_eq. by eexists.
      + rewrite length_fmap. lia.
      + exists (take m bs). by rewrite fmap_take.
      + rewrite length_fmap. lia.
      + exists (take n (drop m bs)). by rewrite fmap_take fmap_drop.
      + done.
    - intros (Hl & Hpad & (_ & bs1 & H1) & (_ & bs2 & H2) & _). split; [done|].
      apply plain_fbytes. intros i fb Hi.
      destruct (decide (i < m)%nat) as [Him|Him].
      + have : (take m fbs) !! i = Some fb by rewrite lookup_take.
        rewrite H1. intros (b & Ha' & Hb)%list_lookup_fmap_Some. simplify_eq. by eexists.
      + have Hin : (i - m < n)%nat by (apply lookup_lt_Some in Hi; lia).
        have : (take n (drop m fbs)) !! (i - m)%nat = Some fb.
        { rewrite lookup_take // lookup_drop. by replace (m + (i - m))%nat with i by lia. }
        rewrite H2. intros (b & Ha' & Hb)%list_lookup_fmap_Some. simplify_eq. by eexists.
  Qed.

  (** [↯{a} (m + n)] is a struct of [↯{a} m] and [↯{a} n] (for an alignment [a] that
      divides [m] and [n]). *)
  Lemma uninit_plus_struct E L m n a :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    eqtype E L (↯{a} (m + n)) (struct_ty (uninit_pair_layout m n a) +[↯{a} m; ↯{a} n]%T)
      uninit_split_structₛ uninit_join_structₛ.
  Proof.
    intros Ha Hm Hn. have Hmn : Nat.divide a (m + n) by apply Nat.divide_add_r.
    apply eqtype_unfold.
    { split.
      - split; fun_ext; by [intros []|intros [[] [[] []]]].
      - split; fun_ext; by [intros []|intros [[] [[] []]]].
      - intros [] bs. rewrite uninit_pair_mty //. cbn [syn_mty syn_meta lm_mty sm_mty syn_val ulm_sz mk_wf_ulm proj1_sig].
        rewrite !uninit_align_eq // decode_pad decode_value_tuple /=.
        case_decide as Hl; [|done]. rewrite /list_slice !length_take !length_drop.
        rewrite !decide_True; [done|lia|lia].
      - by apply syn_bincl_uninit_split_struct.
      - intros []. reflexivity.
      - intros σ [] fv' w _ _. eexists _, _. split; [done|]. split; [apply fv_agree_refl|].
        intros _. rewrite uninit_pair_mty //. destruct w; try done;
          apply check_value_tuple; intros [|[|i]] o f w' Hf _; simplify_eq/=; by destruct w'.
      - by rewrite uninit_pair_mty. }
    iIntros "_!>_". iSplit; [iApply lft_equiv_refl|].
    iSplit; first iModIntro=>/=.
    - iIntros (????). iSplit; iIntros "_"; rewrite /syn_vtable_own /=; done.
    - iSplit.
      + iIntros "!>" ([] ???). rewrite /= /syn_vtable_own /=. iSplit; iIntros; done.
      + iIntros "!>" (?????). iSplit; iIntros; [|by iApply uninit_shr_nodyn].
        iSplit; [by iApply uninit_shr_nodyn|]. iSplit; [by iApply uninit_shr_nodyn|done].
  Qed.
  Lemma uninit_plus_struct_1 E L m n a :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    subtype E L (↯{a} (m + n)) (struct_ty (uninit_pair_layout m n a) +[↯{a} m; ↯{a} n]%T)
      uninit_split_structₛ.
  Proof. intros. by eapply proj1, uninit_plus_struct. Qed.
  Lemma uninit_plus_struct_2 E L m n a :
    is_pow2 a → Nat.divide a m → Nat.divide a n →
    subtype E L (struct_ty (uninit_pair_layout m n a) +[↯{a} m; ↯{a} n]%T) (↯{a} (m + n))
      uninit_join_structₛ.
  Proof. intros. by eapply proj2, uninit_plus_struct. Qed.
End typing.

Global Hint Resolve uninit_resolve
  uninit_plus_struct_1 uninit_plus_struct_2 : lrust_typing.
