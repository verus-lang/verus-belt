From lrust.typing Require Export type own value_ctx shr_bor uniq_bor gmb_cells.
From lrust.typing Require Import programs freeable_util uninit uniq_util bool unit gmb_uniq struct bytes_layout.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full guarded_bor.
Set Default Proof Using "Type".

(** * [PCell] on guarded mutable borrows

(See [design_docs/guarded-mutable-borrows-plan.md].) A [PCell<T>] is an instance [γ]
of the GMB library ([lifetime/guarded_bor.v]) whose placement is the location of the cell
and whose logical contents are the fancy value of the contents ([typing/gmb_cells.v]); the
contents are ordinary memory, the exact fancy bytes [gcont l m fv]. Its two halves are two
types:
- [pcell_ty lm : type (pcellₛ lm)], the cell itself, for contents of (cell) metadata [lm]
  (a [wf_lm], [lang/minirust.v]; the cell of contents of type [𝔄] is [pcell_ty (syn_wlm 𝔄)],
  for any [𝔄], sized or not, §15 of [design_docs/layout-meta-and-slices.md]). Its value is
  the id [g] of the cell, a key of the registry of the cells ([gcell_reg g γ m]), which
  encodes the metadata of the contents ([syn_pmeta g]). The cell is owned by its parent: the
  bytes of a cell at [l] are the contents [gcont l m (FVCell g)], i.e. the move right
  [gmb_a γ l] of the instance if the cell is not zero-sized ([vbytes_own_pcell_ty]); the bytes
  of a zero-sized cell are only its registration. The ownership predicate of the value
  is persistent ([gcell_pers]: the registry entry, the instance invariant, and the bytes
  mask [lazyB]). A [pcell_ty lm] has no MiniRust value, so it lives only in memory; it is
  moved by the generic move rules, which move the contents of the cell with it.
- [cell_points_to_ty ty : type (trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄))], the permission
  ([PointsTo<T>] of Verus): a ghost value [(g, x)] whose ownership is the permission
  [gcell_perm γ m fv] of the instance at the fancy value [fv] of [x] ([cell_own]: the [b] side
  [gmb_b γ fv], and for a zero-sized cell also the move right), together with
  the ownership of [x]. Its sharing predicate is a guard of the permission (at step-index
  [g]) and the sharing predicate of [x].

A shared reference to the cell guards its move right (through the guard of its bytes), and a
shared reference to the permission guards the permission: (L2) gives a guard of the contents,
which is a shared reference to the contents ([type_pcell_borrow_instr],
[typing/pcell_borrow.v]). A unique borrow of the permission and a shared reference to the
cell give a unique borrow of the contents, by the prophetic lend (L3p) of [gmb_lend_uniq]
([type_pcell_borrow_mut_instr]). *)

Implicit Type 𝔄 𝔅: syn_type.

Section pcell.
  Context `{!typeG Σ}.

  (** The persistent facts of the cell [g] (of contents of MiniRust type [m]): its registry
      entry and its instance invariant (both at the erased type [mty_erase m]), and its bytes
      mask. *)
  Definition gcell_pers (g: positive) (γ: gmb_name) (m: mty) : iProp Σ :=
    gcell_reg g γ (mty_erase m) ∗ gmb_inv (gcont_c (mty_erase m)) γ ∗ ⌜gmb_bmask γ = lazyB⌝.

  Global Instance gcell_pers_persistent g γ m : Persistent (gcell_pers g γ m).
  Proof. apply _. Qed.

  Lemma gcell_pers_agree g γ γ' m m' :
    gcell_pers g γ m -∗ gcell_pers g γ' m' -∗ ⌜γ = γ' ∧ mty_erase m = mty_erase m'⌝.
  Proof. iIntros "[H1 _] [H2 _]". iApply (gcell_reg_agree with "H1 H2"). Qed.

  Lemma gcell_pers_erase_eq g γ m m' :
    mty_erase m = mty_erase m' → gcell_pers g γ m ⊣⊢ gcell_pers g γ m'.
  Proof. intros H. by rewrite /gcell_pers H. Qed.

  Lemma gcell_pers_erase g γ m : gcell_pers g γ (mty_erase m) ⊣⊢ gcell_pers g γ m.
  Proof. apply gcell_pers_erase_eq, mty_erase_idem. Qed.

  Lemma gcont_erase_eq l m m' fv : mty_erase m = mty_erase m' → gcont l m fv ⊣⊢ gcont l m' fv.
  Proof. intros H. by rewrite -(gcont_erase l m) H gcont_erase. Qed.

  (** The metadata of a cell has an erased MiniRust type (no safe pointers, [mty_erase]): a
      typed load of a cell checks nothing of its contents. *)
  Definition lm_erased (lm: layout_meta) : Prop := mty_erase (lm_mty lm) = lm_mty lm.

  Lemma lm_erased_cell_meta lm : lm_erased (cell_meta lm).
  Proof. by rewrite /lm_erased lm_mty_cell_meta mty_erase_idem. Qed.

  Lemma lm_erased_syn_wlm 𝔄 : lm_erased (proj1_sig (syn_wlm 𝔄)).
  Proof. rewrite syn_wlm_meta. apply lm_erased_cell_meta. Qed.

  (** The cell of contents of (cell) metadata [lm]: its id [g] is registered at the
      value-dependent MiniRust type of the contents ([syn_vmty g], i.e. [lm_vmty (`lm)] at the
      metadata [syn_pmeta g] encoded in [g]); the id of a sized cell encodes the number of
      fields of its MiniRust type, so that the id of a cell of an array [[T; n]] encodes [n]
      (the unsizing of a cell keeps its id, [typing/pcell_slice.v]). *)
  Program Definition pcell_ty (lm: wf_lm) : type (pcellₛ lm) :=
    @ty_of_st _ _ (pcellₛ lm) ({|
      st_lfts := []; st_E := [];
      st_gho g _ _ _ := (∃ γ, gcell_pers g γ (@syn_vmty (pcellₛ lm) g) ∗
        ⌜lm_sized (`lm) → pcell_slice_len g = mty_nfields (lm_mty (`lm))⌝) ∗ syn_vtable_own g ∗
        ⌜lm_erased (`lm)⌝;
    |}%I : simple_type (pcellₛ lm)).
  Solve Obligations with
    (try (move=> *; apply _)); (try (move=> *; by iIntros "$")); (try (move=> * ? Hin; by apply elem_of_nil in Hin)).
  Next Obligation.
    intros. iIntros "_ _ _". iApply bi.laterN_intro. iIntros "_ _".
    iApply proph_grd_nil. by apply syn_indep_nil.
  Qed.
  Next Obligation. intros. by iIntros "(_ & $ & _)". Qed.
  Next Obligation.
    intros lm E x d g tid G σ fv v ? Hfv Hag. iIntros "_ _ $ $ (_ & _ & %He) !>".
    iApply laterN_except_0_pure_intro. rewrite /syn_mty /= -He. apply check_value_erase.
  Qed.

  Lemma pcell_vtable_own_pmeta (lm: wf_lm) (g: ~~(pcellₛ lm)) : syn_vtable_own g ⊣⊢ pm_vtable_own (syn_pmeta g).
  Proof. done. Qed.

  (** A cell of contents of a layout other than the one of a trait object owns no vtable. *)
  Lemma pcell_vtable_own_nodyn (lm: wf_lm) (g: ~~(pcellₛ lm)) :
    lm_kind (`lm) ≠ MKVtable → syn_vtable_own g ⊣⊢ True.
  Proof.
    intros Hk. rewrite /syn_vtable_own. change (syn_vtables g) with (pm_vtables (syn_pmeta g)).
    have : pm_kind (syn_pmeta g) ≠ MKVtable by rewrite syn_kind_pmeta.
    destruct (syn_pmeta g); [done|done|done].
  Qed.

  Lemma pcell_vtable_own_sized {𝔄} `{!Sized 𝔄} (g: ~~(pcellₛ (syn_wlm 𝔄))) : syn_vtable_own g ⊣⊢ True.
  Proof.
    apply pcell_vtable_own_nodyn. rewrite syn_wlm_meta lm_kind_cell_meta -syn_kind_meta syn_kind_sized //.
  Qed.

  Global Instance pcell_res_own lm : ResOwn (pcell_ty lm).
  Proof. done. Qed.

  Global Instance pcell_send lm : Send (pcell_ty lm).
  Proof. done. Qed.

  Global Instance pcell_sync lm : Sync (pcell_ty lm).
  Proof. apply sync_st. done. Qed.

  Lemma pcell_ty_vmty lm g : ty_vmty (pcell_ty lm) g = @syn_vmty (pcellₛ lm) g.
  Proof. done. Qed.

  Lemma pcell_ty_own lm g d d' tid :
    (pcell_ty lm).(ty_gho_own) g d d' tid ⊣⊢ (∃ γ, gcell_pers g γ (ty_vmty (pcell_ty lm) g) ∗
      ⌜lm_sized (`lm) → pcell_slice_len g = mty_nfields (lm_mty (`lm))⌝) ∗ syn_vtable_own g ∗
      ⌜lm_erased (`lm)⌝.
  Proof. done. Qed.

  Lemma pcell_ty_pers lm g d d' tid :
    (pcell_ty lm).(ty_gho_pers) g d d' tid ⊣⊢ (∃ γ, gcell_pers g γ (ty_vmty (pcell_ty lm) g) ∗
      ⌜lm_sized (`lm) → pcell_slice_len g = mty_nfields (lm_mty (`lm))⌝) ∗ syn_vtable_own g ∗
      ⌜lm_erased (`lm)⌝.
  Proof. done. Qed.

  (** The bytes of a cell are its contents at [FVCell g]: the move right of the instance. *)
  Lemma vbytes_own_pcell_ty lm l g :
    thin_ptr_aligned l (mty_align (ty_vmty (pcell_ty lm) g)) →
    vbytes_own (pcell_ty lm) l g ⊣⊢ gcont l (ty_vmty (pcell_ty lm) g) (FVCell g).
  Proof.
    intros Hal. rewrite /vbytes_own. iSplit.
    - by iIntros "(%fv & %Hfv & _ & C)"; injection Hfv as <-.
    - iIntros "C". iExists _. iSplit; [done|]. iSplit; [done|]. iExact "C".
  Qed.

  Lemma vbytes_own_pcell_gca lm l g γ :
    thin_ptr_aligned l (mty_align (ty_vmty (pcell_ty lm) g)) → mty_size (ty_vmty (pcell_ty lm) g) ≠ 0 →
    gcell_pers g γ (ty_vmty (pcell_ty lm) g) -∗
      vbytes_own (pcell_ty lm) l g ∗-∗ gmb_a γ l ∗ thin_ptr_in_alloc l.
  Proof.
    iIntros (? Hnz) "#[Hreg _]". rewrite vbytes_own_pcell_ty //. iSplit.
    - iIntros "C". iDestruct (gcont_cell_inv with "C") as (γ') "(Hreg' & Ha & Hw)".
      iDestruct (gcell_reg_agree with "Hreg Hreg'") as %[<- _].
      rewrite gcell_mr_nz // /gcell_wit decide_False //. iFrame.
    - iIntros "[Ha #Hw]". iApply (gcont_cell with "Hreg [Ha]").
      + by rewrite gcell_mr_nz.
      + by rewrite /gcell_wit decide_False.
  Qed.

  (** A guard of the (frozen) bytes of a cell of nonzero size is a guard of its move right. *)
  Lemma guard_pcell_gca G n lm l g γ :
    mty_size (ty_vmty (pcell_ty lm) g) ≠ 0 →
    gcell_pers g γ (ty_vmty (pcell_ty lm) g) -∗ vbytes_grd G (↑NllftG) n (pcell_ty lm) l g -∗
    (G &&{↑NllftG; n}&&> gmb_a γ l).
  Proof.
    iIntros (Hnz) "#Hp [_ [%fbs #G1]]". iDestruct (guards_include_pers with "Hp G1") as "G1p".
    iApply (guards_weaken_rhs_point with "G1p"); [apply gmb_a_point|].
    iIntros "[Bytes #Hp']". iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iDestruct (vbytes_own_aligned with "Bytes") as %Hal.
    iDestruct (vbytes_own_pcell_gca lm l with "Hp'") as "[H _]"; [done..|].
    by iDestruct ("H" with "Bytes") as "[$ _]".
  Qed.

  (** A guard of the (frozen) bytes of a cell is a guard of the move right held by its
      bytes ([gcell_mr]: nothing for a zero-sized cell). *)
  Lemma guard_pcell_mr G n lm l g γ :
    gcell_pers g γ (ty_vmty (pcell_ty lm) g) -∗ vbytes_grd G (↑NllftG) n (pcell_ty lm) l g -∗
    (G &&{↑NllftG; n}&&> gcell_mr γ (ty_vmty (pcell_ty lm) g) l).
  Proof.
    iIntros "#Hp #Gb". destruct (decide (mty_size (ty_vmty (pcell_ty lm) g) = 0)) as [Hz|Hnz].
    - rewrite gcell_mr_zst //. iApply guards_true.
    - rewrite gcell_mr_nz //. by iApply (guard_pcell_gca with "Hp Gb").
  Qed.
End pcell.

(** ** The cell of the contents of a type

The cell of contents of type [ty: type 𝔄] is [pcell_ty (syn_wlm 𝔄)]: its metadata is the cell
metadata of [𝔄] ([cell_meta]). Its pointers have the kind of [𝔄], and an id [g] whose metadata
is that of a value [x] ([syn_pmeta g = syn_pmeta x]) gives the cell the value-dependent
MiniRust type, the size, the alignment and the validity of [x]. *)
Section pcell_contents.
  Context `{!typeG Σ}.

  Lemma syn_sized_pcell_wlm 𝔄 : syn_sized (pcellₛ (syn_wlm 𝔄)) = syn_sized 𝔄.
  Proof. apply lm_sized_cell_meta. Qed.

  Global Instance pcell_wlm_sized 𝔄 : Sized 𝔄 → Sized (pcellₛ (syn_wlm 𝔄)).
  Proof. rewrite /Sized syn_sized_pcell_wlm. done. Qed.

  Lemma syn_pmeta_pcell_wlm {𝔄} (g: ~~(pcellₛ (syn_wlm 𝔄))) :
    syn_pmeta g = pcell_pmeta (syn_kind 𝔄) g.
  Proof. rewrite syn_kind_meta /= lm_kind_cell_meta //. Qed.

  (** The value-dependent MiniRust type of a cell is that of its contents, up to the erasure
      of the pointer types. *)
  Lemma lm_vmty_cell_meta_erase lm pm :
    mty_erase (lm_vmty (cell_meta lm) pm) = mty_erase (lm_vmty lm pm).
  Proof.
    induction lm as [sm|em|H hms tm IH|k|u]; cbn [lm_vmty cell_meta].
    - apply mty_erase_idem.
    - destruct pm; [|by rewrite !mty_erase_array mty_erase_idem|];
        change (LMSlice (cell_sm (sm_mty em))) with (cell_meta (LMSlice em));
        by rewrite lm_mty_cell_meta mty_erase_idem.
    - rewrite !mty_erase_sl -(tail_sized_layout_erase H (lm_vmty (cell_meta tm) pm)) IH
        tail_sized_layout_erase !fmap_app /= -list_fmap_compose IH.
      do 2 f_equal. apply list_fmap_ext=> ? m _ /=. apply mty_erase_idem.
    - done.
    - done.
  Qed.

  Lemma pcell_vmty {𝔄} (ty: type 𝔄) (g: ~~(pcellₛ (syn_wlm 𝔄))) x :
    syn_pmeta g = syn_pmeta x →
    mty_erase (ty_vmty (pcell_ty (syn_wlm 𝔄)) g) = mty_erase (ty_vmty ty x).
  Proof. intros H. rewrite pcell_ty_vmty -ty_vmty_eq /syn_vmty H /=. apply lm_vmty_cell_meta_erase. Qed.

  Lemma pcell_valign {𝔄} (ty: type 𝔄) (g: ~~(pcellₛ (syn_wlm 𝔄))) x :
    syn_pmeta g = syn_pmeta x →
    mty_align (ty_vmty (pcell_ty (syn_wlm 𝔄)) g) = mty_align (ty_vmty ty x).
  Proof. intros H. by rewrite -mty_align_erase (pcell_vmty ty g x H) mty_align_erase. Qed.

  (** A cell has the alignment and the vtables of its contents. *)
  Lemma pcell_vptr_ok {𝔄} (ty: type 𝔄) l (g: ~~(pcellₛ (syn_wlm 𝔄))) (x: ~~𝔄) :
    syn_pmeta g = syn_pmeta x → vptr_ok (𝔄:=pcellₛ (syn_wlm 𝔄)) l g ⊣⊢ vptr_ok l x.
  Proof.
    intros Hpm. have Hva := pcell_valign ty g x Hpm. iSplit; iIntros "#V".
    - iDestruct (vptr_ok_aligned (pcell_ty (syn_wlm 𝔄)) with "V") as %Ha.
      iApply (vptr_ok_intro ty); [by rewrite -Hva|]. rewrite -Hpm. by iApply vptr_ok_vtable.
    - iDestruct (vptr_ok_aligned ty with "V") as %Ha.
      iApply (vptr_ok_intro (pcell_ty (syn_wlm 𝔄))); [by rewrite Hva|]. rewrite Hpm.
      by iApply vptr_ok_vtable.
  Qed.

  Lemma pcell_mty {𝔄} (ty: type 𝔄) : ty_mty (pcell_ty (syn_wlm 𝔄)) = mty_erase (ty_mty ty).
  Proof. rewrite -!ty_mty_eq. exact (lm_mty_cell_meta _). Qed.

  Lemma pcell_align {𝔄} (ty: type 𝔄) : ty_align (pcell_ty (syn_wlm 𝔄)) = ty_align ty.
  Proof. by rewrite /ty_align (pcell_mty ty) mty_align_erase. Qed.

  Lemma pcell_size {𝔄} (ty: type 𝔄) : mty_size (ty_mty (pcell_ty (syn_wlm 𝔄))) = mty_size (ty_mty ty).
  Proof. by rewrite (pcell_mty ty) mty_size_erase. Qed.

  Lemma pcell_vsize {𝔄} (ty: type 𝔄) g x :
    syn_pmeta g = syn_pmeta x → ty_vsize (pcell_ty (syn_wlm 𝔄)) g = ty_vsize ty x.
  Proof. intros H. by rewrite /ty_vsize -mty_size_erase (pcell_vmty ty g x H) mty_size_erase. Qed.

  Lemma pcell_vvalid {𝔄} (ty: type 𝔄) l g x :
    syn_pmeta g = syn_pmeta x → ty_vvalid (pcell_ty (syn_wlm 𝔄)) l g = ty_vvalid ty l x.
  Proof.
    intros H. rewrite /ty_vvalid syn_sized_pcell_wlm (pcell_vsize ty g x H) H. done.
  Qed.

  Lemma pcell_own_blk {𝔄} n (ty: type 𝔄) g x :
    syn_pmeta g = syn_pmeta x → own_blk n (pcell_ty (syn_wlm 𝔄)) g = own_blk n ty x.
  Proof. intros H. by rewrite /own_blk syn_sized_pcell_wlm (pcell_vsize ty g x H). Qed.

  Lemma pcell_own_al {𝔄} (ty: type 𝔄) g x :
    syn_pmeta g = syn_pmeta x → own_al (pcell_ty (syn_wlm 𝔄)) g = own_al ty x.
  Proof. intros H. by rewrite !own_al_vmty (pcell_valign ty g x H). Qed.

  (** The value of a pointer to the cell is that of a pointer to its contents. *)
  Lemma pcell_val {𝔄} l (g: ~~(pcellₛ (syn_wlm 𝔄))) (x: ~~𝔄) :
    syn_pmeta g = syn_pmeta x →
    syn_val (𝔄:=at_thin_ptrₛ (pcellₛ (syn_wlm 𝔄))) (l, g) = syn_val (𝔄:=at_thin_ptrₛ 𝔄) (l, x).
  Proof. intros H. exact (f_equal (ptr_val l) H). Qed.

  Lemma pcell_box_val {𝔄} l fbs fbs' (g: ~~(pcellₛ (syn_wlm 𝔄))) (x: ~~𝔄) :
    syn_pmeta g = syn_pmeta x →
    syn_val (𝔄:=boxₛ (pcellₛ (syn_wlm 𝔄))) ((l, fbs), g) = syn_val (𝔄:=boxₛ 𝔄) ((l, fbs'), x).
  Proof. intros H. exact (f_equal (ptr_val l) H). Qed.

  (** The id [g] of a cell of contents [x] encodes the metadata of [x]: its length if [x] is
      unsized ([syn_pmeta x = PMLen n]), the number of fields of the MiniRust type of [𝔄] if
      it is sized, and the metadata of a trait object ([syn_pmeta x = PMVtable vtable m]). This fact
      is recorded by the permission of the cell ([cell_own]), and it is the key chosen at the
      creation of the cell ([cell_key], [type_pcell_new_instr]). *)
  Definition cell_id {𝔄} (g: positive) (x: ~~𝔄) : Prop :=
    pcell_slice_len g = lm_cell_len (syn_meta 𝔄) (syn_pmeta x) ∧
    ∀ vtable m, syn_pmeta x = PMVtable vtable m → pcell_vtable g = (vtable, m).

  (** The key of a new cell of contents of metadata [lm] and [pm]. *)
  Definition cell_key (lm : layout_meta) (pm : ptr_meta) : nat * (thin_ptr * mty) :=
    (lm_cell_len lm pm, if pm is PMVtable vtable m then (vtable, m) else ((1%positive, 0%Z), MBool)).

  Lemma cell_id_key {𝔄} g (x: ~~𝔄) :
    pcell_key g = cell_key (syn_meta 𝔄) (syn_pmeta x) → cell_id g x.
  Proof.
    rewrite /cell_id /pcell_slice_len /pcell_vtable. intros ->. split; [done|]. by intros ?? ->.
  Qed.

  Lemma cell_id_pmeta {𝔄} g (x: ~~𝔄) :
    cell_id g x → syn_pmeta (𝔄:=pcellₛ (syn_wlm 𝔄)) g = syn_pmeta x.
  Proof.
    rewrite /cell_id syn_pmeta_pcell_wlm -(syn_kind_pmeta x).
    destruct (syn_pmeta x) eqn:E; simpl; [done|by intros [-> _]|]. intros [_ Hvtable].
    by rewrite (Hvtable _ _ eq_refl).
  Qed.

  Lemma cell_id_pmeta_eq {𝔄} g (x x': ~~𝔄) :
    syn_pmeta x = syn_pmeta x' → cell_id g x → cell_id g x'.
  Proof. rewrite /cell_id. by intros ->. Qed.

  Lemma mty_nfields_erase m : mty_nfields (mty_erase m) = mty_nfields m.
  Proof.
    destruct m as [| |pt|fs sz al| |]; try done.
    by rewrite mty_erase_tuple /= /fields_erase length_fmap.
  Qed.

  (** The fact of the type of a cell, for an id that encodes the metadata of its contents. *)
  Lemma cell_id_sized {𝔄} g (x: ~~𝔄) :
    cell_id g x → lm_sized (proj1_sig (syn_wlm 𝔄)) →
    pcell_slice_len g = mty_nfields (lm_mty (proj1_sig (syn_wlm 𝔄))).
  Proof.
    rewrite /cell_id syn_wlm_meta lm_sized_cell_meta lm_mty_cell_meta mty_nfields_erase. intros [-> _] Hs.
    by rewrite syn_pmeta_sized.
  Qed.

  (** Conversely, the fact of the type of a sized cell is [cell_id]. *)
  Lemma cell_id_of_sized {𝔄} `{Hs: !Sized 𝔄} g (x: ~~𝔄) :
    (lm_sized (proj1_sig (syn_wlm 𝔄)) → pcell_slice_len g = mty_nfields (lm_mty (proj1_sig (syn_wlm 𝔄)))) →
    cell_id g x.
  Proof.
    rewrite /cell_id syn_wlm_meta lm_sized_cell_meta lm_mty_cell_meta mty_nfields_erase syn_pmeta_sized //.
    intros H. split; [by apply H|done].
  Qed.

  Lemma pcell_vmty_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) (g: ~~(pcellₛ (syn_wlm 𝔄))) :
    ty_vmty (pcell_ty (syn_wlm 𝔄)) g = mty_erase (ty_mty ty).
  Proof.
    rename select (Sized 𝔄) into Hs.
    rewrite pcell_ty_vmty -ty_mty_eq /syn_vmty /= lm_vmty_cell_meta; move: Hs;
      rewrite /Sized /syn_sized /syn_mty; by destruct (syn_meta 𝔄).
  Qed.
End pcell_contents.

Section cell_points_to.
  Context `{!typeG Σ}.

  (** The permission of the cell [g] whose contents are the value [x] of [ty]: the
      permission [gcell_perm] of its instance at the fancy value of [x] (without the tag of a
      trait object, [fv_top]: the contents are the bytes of the concrete value). The id encodes the
      metadata of [x] ([cell_id]), and the cell is registered at the value-dependent MiniRust
      type of [x] ([ty_vmty]): for a sized [ty], its MiniRust type ([cell_own_sized]); for a
      slice, the array of its elements. *)
  Definition cell_own {𝔄} (ty: type 𝔄) (g: positive) (x: ~~𝔄) : iProp Σ :=
    ∃ γ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜cell_id g x⌝ ∗ gcell_pers g γ (ty_vmty ty x) ∗
      gcell_perm γ (ty_vmty ty x) (fv_top fv).

  (** Its persistent part. *)
  Definition cell_pers {𝔄} (ty: type 𝔄) (g: positive) (x: ~~𝔄) : iProp Σ :=
    ∃ γ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜cell_id g x⌝ ∗ gcell_pers g γ (ty_vmty ty x).

  (** Its sharing predicate: a guard of the permission. *)
  Definition cell_shr {𝔄} (ty: type 𝔄) (κ: lft) (g: positive) (x: ~~𝔄) (n: nat) : iProp Σ :=
    ∃ γ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜cell_id g x⌝ ∗ gcell_pers g γ (ty_vmty ty x) ∗
      (@[κ] &&{↑NllftG; n}&&> gcell_perm γ (ty_vmty ty x) (fv_top fv)).

  Global Instance cell_pers_persistent {𝔄} (ty: type 𝔄) g x : Persistent (cell_pers ty g x).
  Proof. apply _. Qed.
  Global Instance cell_shr_persistent {𝔄} (ty: type 𝔄) κ g x n : Persistent (cell_shr ty κ g x n).
  Proof. apply _. Qed.

  Lemma cell_own_pers {𝔄} (ty: type 𝔄) g x : cell_own ty g x -∗ cell_pers ty g x.
  Proof. iIntros "(%γ & %fv & % & % & #P & _)". iExists γ, fv. by iFrame "P". Qed.

  Lemma cell_own_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) g x :
    cell_own ty g x ⊣⊢ ∃ γ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜cell_id g x⌝ ∗
      gcell_pers g γ (ty_mty ty) ∗ gcell_perm γ (ty_mty ty) fv.
  Proof.
    rewrite /cell_own ty_vmty_sized.
    iSplit; iIntros "(%γ & %fv & %Hfv & R)"; iExists γ, fv; iSplit; [done| |done|];
      by rewrite (ty_fval_top_sized ty x fv Hfv).
  Qed.

  Lemma cell_shr_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) κ g x n :
    cell_shr ty κ g x n ⊣⊢ ∃ γ fv, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜cell_id g x⌝ ∗
      gcell_pers g γ (ty_mty ty) ∗ (@[κ] &&{↑NllftG; n}&&> gcell_perm γ (ty_mty ty) fv).
  Proof.
    rewrite /cell_shr ty_vmty_sized.
    iSplit; iIntros "(%γ & %fv & %Hfv & R)"; iExists γ, fv; iSplit; [done| |done|];
      by rewrite (ty_fval_top_sized ty x fv Hfv).
  Qed.

  (** With the persistent part, the permission is the permission of the instance. *)
  Lemma cell_own_gcell_perm {𝔄} (ty: type 𝔄) g x γ fv :
    ty.(ty_fval) x = Some fv → cell_id g x →
    gcell_pers g γ (ty_vmty ty x) -∗ □ (cell_own ty g x ↔ gcell_perm γ (ty_vmty ty x) (fv_top fv)).
  Proof.
    iIntros (Hfv Hid) "#Hp !>". iSplit.
    - iIntros "(%γ' & %fv' & %Hfv' & _ & #Hp' & B)". rewrite Hfv in Hfv'. injection Hfv' as <-.
      by iDestruct (gcell_pers_agree with "Hp Hp'") as %[<- _].
    - iIntros "B". iExists γ, fv. by iFrame "Hp B".
  Qed.

  Lemma cell_shr_lft_mono {𝔄} (ty: type 𝔄) κ κ' g x n n' :
    (@[κ'] &&{↑NllftG; n'}&&> @[κ]) -∗ cell_shr ty κ g x n -∗ cell_shr ty κ' g x (n + n').
  Proof.
    iIntros "#Incl (%γ & %fv & % & % & #Hp & #G)". iExists γ, fv. iFrame "Hp".
    do 2 (iSplit; [done|]).
    rewrite Nat.add_comm. iApply (guards_transitive_additive with "Incl G").
  Qed.

  Lemma cell_shr_mono {𝔄} (ty: type 𝔄) κ g x n n' :
    n ≤ n' → cell_shr ty κ g x n -∗ cell_shr ty κ g x n'.
  Proof.
    iIntros (?) "(%γ & %fv & % & % & #Hp & #G)". iExists γ, fv. iFrame "Hp".
    do 2 (iSplit; [done|]).
    by iApply (lguards_weaken_later with "G").
  Qed.

  (** Sharing the permission: a borrow of it is a guard of the permission of the instance
      (at step-index [0], since it is timeless), without a step. *)
  Lemma cell_own_share {𝔄} (ty: type 𝔄) E κ g x :
    ↑Nllft ⊆ E →
    llft_ctx -∗ cell_pers ty g x -∗ &{κ} (cell_own ty g x) ={E}=∗ cell_shr ty κ g x 0.
  Proof.
    iIntros (?) "#LFT (%γ & %fv & %Hfv & %Hid & #Hp) Bor".
    iDestruct (cell_own_gcell_perm with "Hp") as "#Iff"; [done..|].
    iDestruct (llftl_bor_iff _ _ (gcell_perm γ (ty_vmty ty x) (fv_top fv)) with "[] Bor") as "Bor".
    { iIntros "!> !>". iApply "Iff". }
    iMod (llftl_bor_guard_later with "LFT Bor") as "#G"; [done|].
    iModIntro. iExists γ, fv. iFrame "Hp". do 2 (iSplit; [done|]).
    by iApply guards_remove_later_rhs.
  Qed.

  Program Definition cell_points_to_ty {𝔄} (ty: type 𝔄) :
      type (trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)) :=
    {| ty_lfts := ty.(ty_lfts);
      ty_E := ty.(ty_E);
      ty_gho_own x d g tid := cell_own ty x.1 x.2 ∗ ty.(ty_gho_own) x.2 d g tid;
      ty_gho_res x d g tid := cell_own ty x.1 x.2 ∗ ty.(ty_gho_res) x.2 d g tid;
      ty_gho_pers x d g tid := cell_pers ty x.1 x.2 ∗ ty.(ty_gho_pers) x.2 d g tid;
      ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
      ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
      ty_shr κ x d g tid := cell_shr ty κ x.1 x.2 g ∗ ty.(ty_shr) κ x.2 d g tid;
    |}%I.
  Next Obligation.
    move => 𝔄 ty d g d' g' x tid ??/=. iIntros "[$ Hgho]".
    iDestruct (ty.(ty_gho_own_depth_mono) with "Hgho") as "[$ Hwand]"; [done..|].
    iIntros "[$ Hgho]". by iApply "Hwand".
  Qed.
  Next Obligation.
    move => 𝔄 ty d g d' g' x tid ??/=. iIntros "[$ H]".
    by iApply (ty.(ty_gho_pers_depth_mono) with "H").
  Qed.
  Next Obligation.
    intros 𝔄 ty x d g tid. iIntros "[A1 A2]". iSplitL "A1"; [by iApply cell_own_pers|].
    by iApply ty_gho_pers_impl.
  Qed.
  Next Obligation.
    intros 𝔄 ty κ κ' x n d g tid. iIntros "#Incl [Pt Shr]". iSplit.
    - by iApply (cell_shr_lft_mono with "Incl Pt").
    - iApply (ty_shr_lft_mono with "Incl Shr").
  Qed.
  Next Obligation.
    intros 𝔄 ty κ d g d' g' x tid ??. iIntros "[Pt Shr]". iSplit.
    - by iApply (cell_shr_mono with "Pt").
    - by iApply (ty_shr_depth_mono with "Shr").
  Qed.
  Next Obligation.
    intros 𝔄 ty E κ x d g tid G ??. iIntros "#LFT #Incl [#Pers #Pers'] #Gκ G Bor". simpl.
    iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [solve_ndisj|].
    iMod (cell_own_share with "LFT Pers Pt") as "#Pt"; [solve_ndisj|].
    iMod (ty_share with "LFT Incl Pers' Gκ G Bor") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">[$ $] !>".
    iApply (cell_shr_mono with "Pt"); lia.
  Qed.
  Next Obligation.
    intros 𝔄 ty κ x n0 d g tid R.
    iIntros "#LFT #Incl [_ #Shr]".
    iDestruct (ty_shr_guard_proph ty κ x.2 n0 d g tid R with "LFT Incl Shr") as "G".
    iNext. iIntros "#Rκ". iDestruct ("G" with "Rκ") as "G'".
    iApply (proph_grd_eq _ _ (λ π, (vπ (𝔄:=pcellₛ (syn_wlm 𝔄)) x.1 π, vπ x.2 π))); [done|].
    iApply (proph_grd_pair with "[] G'"). iApply proph_grd_nil.
    by apply (syn_indep_nil (𝔄:=pcellₛ (syn_wlm 𝔄))).
  Qed.
  Next Obligation.
    intros 𝔄 ty x d g tid. iIntros "[$ A]". by iApply ty_gho_res_of_own.
  Qed.
  Next Obligation.
    intros 𝔄 ty x d g tid. iIntros "[A1 A2]". iSplitL "A1"; [by iApply cell_own_pers|].
    by iApply ty_gho_pers_of_res.
  Qed.
  Next Obligation.
    intros 𝔄 ty E κ x d g tid G ??. iIntros "#LFT #Incl #Gκ G [Pt R]". simpl.
    iDestruct (cell_own_pers with "Pt") as "#Pers".
    iMod (llftl_borrow _ κ with "LFT [Pt]") as "[BorPt InhPt]"; [solve_ndisj|iNext; iExact "Pt"|].
    iMod (cell_own_share with "LFT Pers BorPt") as "#Pt"; [solve_ndisj|].
    iMod (ty_share_res with "LFT Incl Gκ G R") as "Shr"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Shr"). iIntros ">($ & $ & Inh) !>".
    iSplit; [iApply (cell_shr_mono with "Pt"); lia|].
    iIntros "#†". iMod ("InhPt" with "†") as "PtO". iMod ("Inh" with "†") as "R".
    iModIntro. iNext. iFrame.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Global Instance cell_points_to_res_own {𝔄} (ty: type 𝔄) :
    ResOwn ty → ResOwn (cell_points_to_ty ty).
  Proof. move=> ? x d g tid /=. by rewrite res_own. Qed.

  Global Instance cell_points_to_send {𝔄} (ty: type 𝔄) :
      Send ty → Send (cell_points_to_ty ty).
  Proof. move=> Hsend tid tid' x d g /=. by rewrite (Hsend tid tid'). Qed.

  Global Instance cell_points_to_sync {𝔄} (ty: type 𝔄) :
      Sync ty → Sync (cell_points_to_ty ty).
  Proof.
    move=> HSync tid tid' x d g.
    destruct (HSync tid tid' x.2 d g) as [Hgho [Hpers Hshr]].
    split; [by rewrite /= Hgho|]. split; [by rewrite /= Hpers|].
    move=> κ /=. by rewrite Hshr.
  Qed.

  Lemma cell_points_to_bsize {𝔄} (ty: type 𝔄) : ty_bsize (cell_points_to_ty ty) = 0.
  Proof. by rewrite /ty_bsize -ty_mty_eq. Qed.

  Lemma cell_points_to_cbytes {𝔄} (ty: type 𝔄) l x :
    cbytes (cell_points_to_ty ty) x l ⊣⊢ True.
  Proof. rewrite /cbytes bytes_own_zst_true //. Qed.
End cell_points_to.

(** * Creating and destroying a [PCell]

A [PCell] (or any value that contains cells) is moved by the generic move rules: a typed
[Load] out of a place ([type_move_place_instr]) moves its cells out with the loaded value
([val_cells]), and a typed [Store] of the loaded value ([type_write_place_instr]) puts them
back at the new location; a [MemCopy] into a place ([type_memcpy_move_place_instr]) moves
them verbatim. *)
Section pcell_rules.
  Context `{!typeG Σ}.

  (** [PCell::new], for any [T] ([T: ?Sized]): the contents of a box become a cell (a new
      instance of the GMB library, registered, [gcell_create], with an id that encodes the
      metadata of the contents, [cell_id]). Afterwards the box holds the cell, and the permission is
      returned (a ghost value). The box keeps its value (a fat pointer for unsized contents):
      the metadata of the cell is that of the contents. *)
  Definition PCellNew : val := (λ: ["p"], MkTuple [])%V.

  Lemma type_pcell_new_instr {𝔄} n (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n ty] (PCellNew [p])
      (λ v, +[p ◁ᵥ own_ty n (pcell_ty (syn_wlm 𝔄)); v ◁ᵥ cell_points_to_ty ty])
      (λ post '-[((l, bs), x)], λ mask π,
        ∀ (g: ~~(pcellₛ (syn_wlm 𝔄))) fb, syn_pmeta g = syn_pmeta x → syn_vfbytes_ok g fb →
          post -[((l, fb), g); (g, x)] mask π).
  Proof.
    iIntros (tid post mask iκs [[[l bs] x] []]) "#LFT #LCNT #TIME _ _ _ $ I [p _] Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC $]".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ Own]".
    rewrite /PCellNew. wp_bind p.
    iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    destruct d as [|d]; [done|].
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & Gho)".
    iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iDestruct "Bytes" as (fv Hfv Hal) "C".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + 1) with "£") as "[£1 £2]"; [rewrite /advance_credits; lia|].
    iMod (gcont_zst_decode with "GC £2 C") as "[C %Hdz]"; [apply union_least; [solve_lazyE|solve_ndisj]|apply ty_vmty_wf|].
    iMod (gcell_create _ _ _ _ (cell_key (syn_meta 𝔄) (syn_pmeta x)) with "GC C")
      as (g γ) "([%Hbm %Hkey] & #Hreg & #GI & B & C)"; [solve_ndisj|done|].
    have Hid := cell_id_key g x Hkey.
    have Hpm := cell_id_pmeta g x Hid.
    iMod (lc_fupd_elim_later with "£1 Gho") as "Gho".
    wp_rec.
    eapply (tac_wp_pure []); [apply (pure_mk_tuple [])|done|tc_solve|simpl; iApply wp_value].
    have Hvm := pcell_vmty ty g x Hpm.
    iAssert (vbytes_own (pcell_ty (syn_wlm 𝔄)) l g) with "[C]" as "C".
    { iExists _. iSplit; [done|]. rewrite (pcell_valign ty g x Hpm) (gcont_erase_eq _ _ _ _ Hvm).
      by iFrame "C". }
    iDestruct (vbytes_own_frz with "C") as (fb) "C".
    iDestruct (vbytes_frz_vfbytes_ok with "C") as %Hfb.
    iDestruct (ty_gho_own_vtable with "Gho") as "#Vx".
    iExists -[((l, fb), g); (g, x)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. by apply Hpost. }
    iSplitL "Free C"; [|iSplitL; [|done]].
    - iExists _. iSplit; [done|].
      rewrite -(val_own_intro_sep _ _ _ _ w (S d)); [|done|].
      2:{ by rewrite -ty_val_eq (pcell_box_val l fb bs g x Hpm). }
      iFrame "⧖". iSplitL "C"; [|iSplitL].
      + done.
      + rewrite /= (pcell_own_blk n ty g x Hpm) (pcell_own_al ty g x Hpm) (pcell_vsize ty g x Hpm) (pcell_vvalid ty l g x Hpm).
        iFrame "Free". iSplit; [done|]. by rewrite (pcell_vptr_ok ty l g x Hpm).
      + iNext. rewrite pcell_ty_own. iSplit; last first.
        { iDestruct (syn_vtable_own_pmeta with "Vx") as "V'".
          rewrite pcell_vtable_own_pmeta Hpm. iFrame "V'". iPureIntro. apply lm_erased_syn_wlm. }
        iExists γ. rewrite /gcell_pers Hvm. iFrame "Hreg GI". iSplit; [done|].
        iPureIntro. by apply (cell_id_sized g x Hid).
    - rewrite tctx_val_val. iExists (S d). iSplit; [done|]. iFrame "⧖".
      iSplitL "B"; [iExists γ, fv; by iFrame "Hreg GI B"|].
      iDestruct (ty_gho_own_depth_mono ty d (S d) (S d) (S d) with "Gho") as "[$ _]"; lia.
  Qed.

  (** The struct of a cell and its permission, for contents of MiniRust type [m]. *)
  Definition pcell_pair_layout (m: mty) : struct_layout :=
    SL [0; mty_size m]%nat (mty_size m) (mty_align m).
  Global Arguments pcell_pair_layout : simpl never.
  Definition pcell_pair_ty {𝔄} (ty: type 𝔄) :
      type (structₛ (pcell_pair_layout (syn_mty 𝔄))
        [pcellₛ (syn_wlm 𝔄); trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)]) :=
    struct_ty (pcell_pair_layout (syn_mty 𝔄)) +[pcell_ty (syn_wlm 𝔄); cell_points_to_ty ty].

  (** The form of [PCell::new] where the box holds the cell and the (zero-sized)
      permission, as a struct ([pcell_pair_ty]: the cell at offset [0], the permission after
      it, no padding). *)
  Definition PCellFromOwn : val := (λ: ["p"], "p")%V.

  Lemma pcell_pair_lay 𝔄 :
    struct_lay (pcell_pair_layout (syn_mty 𝔄))
      (syn_mty <$> [pcellₛ (syn_wlm 𝔄); trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)]) =
    pcell_pair_layout (syn_mty 𝔄).
  Proof.
    apply struct_lay_wf_eq. split; [done|]. rewrite /sl_mty /pcell_pair_layout /= lm_mty_cell_meta.
    fold_syn_meta. rewrite ?mty_size_erase ?mty_align_erase.
    constructor.
    - intros i j o1 m1 o2 m2 Hij H1 H2.
      destruct i as [|[|i]], j as [|[|j]]; simplify_eq/=; rewrite ?mty_size_erase; lia.
    - rewrite Forall_cons Forall_singleton /= mty_size_erase. lia.
    - constructor; [simpl; apply mty_wf_erase, syn_mty_wf|]. constructor; [|constructor]. simpl.
      apply mty_wf_tuple_nil; [apply is_pow2_1|apply Nat.divide_0_r].
    - have Hm := syn_mty_wf 𝔄. split_and!.
      + by apply mty_align_pow2.
      + by apply mty_align_divide.
      + constructor; [split; [apply Nat.divide_0_r|rewrite /= mty_align_erase; apply Nat.divide_refl]|].
        constructor; [split; apply Nat.divide_1_l|constructor].
  Qed.

  Lemma pcell_pair_bsize {𝔄} (ty: type 𝔄) : ty_bsize (pcell_pair_ty ty) = ty_bsize ty.
  Proof.
    rewrite (ty_bsize_eq (pcell_pair_ty ty)) (ty_bsize_eq ty) syn_bsize_struct /struct_size
      pcell_pair_lay //.
  Qed.

  Lemma pcell_pair_align {𝔄} (ty: type 𝔄) : ty_align (pcell_pair_ty ty) = ty_align ty.
  Proof.
    rewrite (ty_align_eq (pcell_pair_ty ty)) (ty_align_eq ty) syn_align_struct pcell_pair_lay //.
  Qed.

  Lemma bytes_own_pcell_pair {𝔄} (ty: type 𝔄) l g y :
    bytes_own (pcell_pair_ty ty) l -[g; y] ⊣⊢ bytes_own (pcell_ty (syn_wlm 𝔄)) l g.
  Proof.
    rewrite (bytes_own_struct_pad _ _ +[pcell_ty (syn_wlm 𝔄); cell_points_to_ty ty])
      /struct_offsets /struct_fields /struct_size pcell_pair_lay /= shift_thin_ptr_0_nat.
    rewrite (bytes_own_zst_true (cell_points_to_ty ty)); [|apply cell_points_to_bsize|by rewrite ty_align_eq|done].
    iSplit; [by iIntros "[[$ _] _]"|]. iIntros "B".
    iDestruct (bytes_own_aligned with "B") as %Hal. iFrame "B". iSplit; [done|].
    rewrite /struct_pad. iSplit; last first.
    { iPureIntro. rewrite -(ty_align_eq (pcell_pair_ty ty)) pcell_pair_align -(pcell_align ty).
      done. }
    rewrite /struct_size /struct_fields /struct_offsets ?pcell_pair_lay /=.
    iExists (replicate (mty_size (syn_mty 𝔄)) inhabitant). rewrite length_replicate.
    iSplit; [done|].
    iApply big_sepL_intro. iIntros "!>" (i b Hi).
    apply lookup_replicate in Hi as [_ Hi]. rewrite decide_True //.
    exists (0%nat, lm_mty (cell_meta (syn_meta 𝔄))). split; [by left|].
    rewrite /= lm_mty_cell_meta mty_size_erase. fold_syn_meta. lia.
  Qed.

  Lemma type_pcell_from_own_instr {𝔄} `{!Sized 𝔄} n (ty: type 𝔄) p E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n ty] (PCellFromOwn [p])
      (λ v, +[v ◁ᵥ own_ty n (pcell_pair_ty ty)])
      (λ post '-[((l, bs), x)], λ mask π, ∀ g fb,
        syn_vfbytes_ok (𝔄:=structₛ (pcell_pair_layout (syn_mty 𝔄))
          [pcellₛ (syn_wlm 𝔄); trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)]) -[g; (g, x)] fb →
        post -[((l, fb), -[g; (g, x)])] mask π).
  Proof.
    iIntros (tid post mask iκs [[[l bs] x] []]) "#LFT #LCNT #TIME _ _ _ $ I [p _] Obs".
    iDestruct (invctx_interp_gcells with "I") as "[#GC $]".
    iDestruct (tctx_val_elim with "p") as (vp Hp w d [-> Hw]) "[#⧖ Own]". inv_ptr_val Hw.
    have Hm := ty_mty_wf ty.
    rewrite /PCellFromOwn. wp_bind p.
    iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    destruct d as [|d]; [done|].
    iEval (rewrite /= vbytes_frz_sized ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized) in "Own".
    iDestruct "Own" as "(Bytes & Free & Gho)". iDestruct (bytes_frz_own with "Bytes") as "Bytes".
    iDestruct (bytes_own_fval with "Bytes") as %[fv Hfv].
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    rewrite (bytes_own_gcont _ _ _ fv) //.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken 1 with "£") as "£"; [rewrite /advance_credits; lia|].
    iMod (gcont_zst_decode with "GC £ Bytes") as "[Bytes %Hdz]"; [apply union_least; [solve_lazyE|solve_ndisj]|done|].
    iMod (gcell_create _ _ _ _ (cell_key (syn_meta 𝔄) (syn_pmeta x)) with "GC Bytes")
      as (g γ) "([%Hbm %Hkey] & #Hreg & #GI & B & C)"; [solve_ndisj|done|].
    have Hid := cell_id_key g x Hkey.
    wp_rec.
    iAssert (vbytes_own (pcell_pair_ty ty) l -[g; (g, x)]) with "[C]" as "C".
    { rewrite vbytes_own_sized bytes_own_pcell_pair -vbytes_own_sized vbytes_own_pcell_ty;
        [|by rewrite (pcell_vmty_sized ty) mty_align_erase].
      rewrite (pcell_vmty_sized ty) gcont_erase. done. }
    iDestruct (vbytes_own_frz with "C") as (fb) "C".
    iDestruct (vbytes_frz_vfbytes_ok with "C") as %Hfb.
    iExists -[((l, fb), -[g; (g, x)])]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. by apply Hpost. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S d).
    iSplit; [iPureIntro; by eapply syn_val_box_valid|].
    iFrame "⧖". iSplitL "C"; [|iSplitL "Free"].
    - done.
    - rewrite ?own_blk_sized ?own_al_sized ty_vsize_sized ty_vvalid_sized pcell_pair_bsize
        pcell_pair_align !vptr_ok_Sized -(ty_align_eq (pcell_pair_ty ty)) -(ty_align_eq ty)
        pcell_pair_align. done.
    - iNext. simpl.
      iSplitR; [iSplit; [iExists γ; rewrite -pcell_ty_vmty (pcell_vmty_sized ty) /gcell_pers mty_erase_idem; iFrame "Hreg GI";
        iSplit; [done|]; iPureIntro; by apply (cell_id_sized g x Hid)|rewrite pcell_vtable_own_sized; iSplit; [done|iPureIntro; apply lm_erased_syn_wlm]]|].
      iSplitL; [|done].
      iSplitL "B"; [rewrite cell_own_sized; iExists γ, fv; by iFrame "Hreg GI B"|]. done.
  Qed.

  (** [PCell::into_inner], for any [T]: a box holding a cell and the permission of the cell
      give back a box holding the contents (the instance is destroyed, [gcell_destroy]). The
      metadata of the contents is that of the cell ([cell_id] of the permission). *)
  Definition PCellIntoInner : val := (λ: ["pcell"; "perm"], "pcell")%V.

  Lemma type_pcell_into_inner_instr {𝔄} n (ty: type 𝔄) p q E L I :
    typed_instr E L I +[p ◁ᵥ own_ty n (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ cell_points_to_ty ty]
      (PCellIntoInner [p; q]) (λ v, +[v ◁ᵥ own_ty n ty])
      (λ post '-[((l, bs), g); (g', x)], λ mask π, g = g' ∧
        ∀ fb, syn_vfbytes_ok x fb → post -[((l, fb), x)] mask π).
  Proof.
    iIntros (tid post mask iκs [[[l bs] g] [[g' x] []]]) "#LFT #LCNT #TIME #PROPH _ _ $ $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p") as (vp Hp wp dp [-> Hwp]) "[#⧖p Own]".
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q [Pt Gho]]".
    rewrite /PCellIntoInner.
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind q. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    destruct dp as [|dp]; [done|].
    iDestruct "Own" as "(Bytes & (Free & %Hv & #Vp) & _)". iDestruct (vbytes_frz_own with "Bytes") as "Bytes".
    iDestruct (vbytes_own_aligned with "Bytes") as %Hal.
    iDestruct "Pt" as (γ fv Hfv Hid) "[#Hp B]".
    have Hpm := cell_id_pmeta g x Hid.
    have Hvm := pcell_vmty ty g x Hpm.
    iDestruct "Hp" as "(Hreg & GI & _)".
    rewrite vbytes_own_pcell_ty // (gcont_erase_eq _ _ _ _ Hvm).
    iMod (gcell_destroy with "Hreg GI Bytes B") as "C"; [solve_ndisj|].
    iApply (wp_persistent_time_receipt with "TIME ⧖q"); [done|]. iIntros "_ #⧖S".
    iAssert (vbytes_own ty l x) with "[C]" as "C".
    { iExists fv. iSplit; [done|]. rewrite -(pcell_valign ty g x Hpm). by iFrame "C". }
    iDestruct (vbytes_own_frz with "C") as (fb) "C".
    iDestruct (vbytes_frz_vfbytes_ok with "C") as %Hfb.
    wp_rec. iExists -[((l, fb), x)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). intros π [_ Hπ]. by apply Hπ. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S dq).
    iSplit. { iPureIntro. by rewrite -ty_val_eq -(pcell_box_val l bs fb g x Hpm). }
    iFrame "⧖S". iSplitL "C"; [done|].
    iSplitL "Free".
    - rewrite -(pcell_own_blk n ty g x Hpm) -(pcell_own_al ty g x Hpm) -(pcell_vsize ty g x Hpm) -(pcell_vvalid ty l g x Hpm).
      iFrame "Free". iSplit; [done|]. by rewrite -(pcell_vptr_ok ty l g x Hpm).
    - iNext. iDestruct (ty_gho_own_depth_mono ty dq dq dq (S dq) with "Gho") as "[$ _]"; lia.
  Qed.
End pcell_rules.

(** * Lends of the contents of a cell

The prophetic lend (L3p) of [gmb_lend_uniq] ([typing/gmb_uniq.v]) for cells: a guard of the
bytes of a cell at [l] (that is, of its move right) and the body of a unique borrow at [κ] of
its permission give the body of a fresh unique borrow at [κ] of the contents of the cell, at
[l]; the prophecy variable of the permission is resolved to [(g, _)] of the prophecy variable
of the contents. *)
Section pcell_lend.
  Context `{!typeG Σ}.

  Lemma pcell_lend_uniq {𝔄} (ty: type 𝔄) κ l g γ n l' x ξi d gi idx tid E G :
    Timeless G → lazyE ⊆ E → ↑NllftG ⊆ E → cell_id g x →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ gcell_pers g γ (ty_vmty ty x) -∗
    vbytes_shr κ n (pcell_ty (syn_wlm 𝔄)) l g -∗
    κ ⊑ ty_lft ty -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £ (5 + n + (1 + n) + n) -∗
    uniq_body (cell_points_to_ty ty) (g, x) ξi d gi idx κ tid l' ={E}=∗ ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar (𝔄:=trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)) (g, x) ξi)).1 =
        (g, (π (uniq_prvar x ζi)).1)⟩ ∗
      uniq_body ty x ζi d gi ζidx κ tid l ∗ G.
  Proof.
    iIntros (HG HE HE' Hid) "#LFT #PROPH #UNIQ #Hp #Gb #In #Gk G [[[£5 £n] £1n] £a] Body".
    have Hpm := cell_id_pmeta g x Hid. have Hvm := pcell_vmty ty g x Hpm.
    iDestruct (vbytes_grd_trans_r with "Gk Gb") as "Gb'".
    iMod (vbytes_grd_aligned with "Gb' G £a") as "[G %Hal]"; [done|].
    rewrite (pcell_valign ty g x Hpm) in Hal.
    destruct (decide (mty_size (ty_vmty ty x) = 0)) as [Hz|Hnz].
    { (* a zero-sized cell: no lend; the borrow of the permission becomes a borrow of the
         contents, which are persistent and have no bytes; the back-map gives the new
         contents to the instance, through the permission (both sides) *)
      iDestruct "Hp" as "(#Hreg & #GI & %Hbm)".
      iDestruct (lc_weaken 1 with "£5") as "£1"; [lia|].
      have HN : ↑Nllft ⊆ lazyE by rewrite /lazyE; set_solver.
      iMod (uniq_body_transform_bytes (cell_points_to_ty ty) ty (g, x) x d gi ξi idx κ tid l' l E G
        (λ y _, (g, y)) (λ v _, (g, v)) (λ _, []) (λ d1 g1, (d1, g1))
        (λ fbs' w' w, ⌜w = fv_lift (VTuple [])⌝ ∗ □ gcont_c (ty_vmty ty x) l (fv_top w') fbs')%I True%I
        with "LFT PROPH UNIQ In [] [] Gk G £1 Body") as (ζi ζidx) "(_ & Obs & Body & G)".
      { by exists snd. }
      { done. }
      { by rewrite /lazyE in HE. }
      { done. }
      { iApply lft_incl_refl. }
      { iIntros "[[Pt Gho] _]".
        iMod (bi.later_exist_except_0 with "Pt") as (γ') "Pt".
        iMod (bi.later_exist_except_0 with "Pt") as (fv') "(>%Hfv' & _ & [>Hreg' _] & >P)".
        iDestruct (gcell_reg_agree with "Hreg Hreg'") as %[<- _].
        rewrite gcell_perm_zst //. iDestruct "P" as "[Ha Hb]".
        iMod (gmb_acc (gcont_c (mty_erase (ty_vmty ty x))) with "GI Ha Hb") as "[[%fbs C] Cl]"; [set_solver|].
        iEval (rewrite gcont_c_erase) in "C".
        iDestruct (gcont_c_zst_pers _ _ l with "C") as "#C0"; [done|].
        iMod ("Cl" $! gcell_zloc (fv_top fv') with "[C]") as "[Ha Hb]".
        { iExists fbs. by rewrite gcont_c_erase. }
        iModIntro. iFrame "Gho". iSplitR.
        { iExists fv'. iSplit; [done|]. iSplit; [done|]. by iApply gcont_of_c. }
        iSplitR; [by iIntros (d1 g1) "$"|]. iSplitR.
        { iIntros (w' fbs') "(%x0 & %Hx0 & %Hm0 & B)".
          have Hvm0 : ty_vmty ty x0 = ty_vmty ty x by rewrite /ty_vmty Hm0.
          rewrite (vbytes_frz_gcont_c ty l x0 w'); [|by rewrite Hvm0|done]. rewrite Hvm0.
          iDestruct (gcont_c_zst_pers _ _ l with "B") as "#B'"; [done|].
          iModIntro. iExists (fv_lift (VTuple [])). iSplitL; [|iSplit; [done|iModIntro; iExact "B'"]].
          iExists (g, x). do 2 (iSplit; [done|]).
          iClear "B". iApply (vbytes_own_zst (cell_points_to_ty ty) l'); [by rewrite ty_vsize_sized|].
          rewrite -/(rbytes _ _ l') rbytes_sized cell_points_to_cbytes. done. }
        iIntros (y1 fbs1 d1 g1 w' w Hy1 Hm1) "[-> #C1] Gho".
        iMod (gmb_acc (gcont_c (mty_erase (ty_vmty ty x))) with "GI Ha Hb") as "[_ Cl]"; [done|].
        iMod ("Cl" $! gcell_zloc (fv_top w') with "[]") as "[Ha Hb]".
        { iExists fbs1. rewrite gcont_c_erase. by iApply (gcont_c_zst_thin_ptr with "C1"). }
        iModIntro. iSplit; [done|]. iFrame "Gho". iExists γ, w'. iSplit; [done|].
        iSplit; [iPureIntro; eapply cell_id_pmeta_eq; [|exact Hid]; by rewrite Hm1|].
        have Hvm1 : ty_vmty ty y1 = ty_vmty ty x by rewrite /ty_vmty Hm1.
        rewrite Hvm1 gcell_perm_zst //. by iFrame "Hreg GI Ha Hb". }
      iModIntro. iExists ζi, ζidx. by iFrame. }
    iDestruct (guard_pcell_gca _ _ (syn_wlm 𝔄) l g γ with "[] Gb") as "#Ga".
    { by rewrite -mty_size_erase Hvm mty_size_erase. }
    { by rewrite (gcell_pers_erase_eq _ _ _ _ Hvm). }
    iDestruct "Hp" as "(#Hreg & #GI & %Hbm)".
    iMod (gmb_lend_uniq (gcont_c (mty_erase (ty_vmty ty x))) (cell_points_to_ty ty) ty (λ y, (g, y)) (λ y, (g, y))
      (fv_lift (VTuple [])) γ l l' x ξi d gi idx κ tid E G n
      with "LFT PROPH UNIQ GI [] [] Ga In [] Gk G £5 £n £1n Body") as (ζi ζidx) "(Obs & Body & G)".
    { by exists snd. }
    { done. }
    { done. }
    { done. }
    { intros fv0 Hy. rewrite /rbytes -gcont_c_ex gcont_erase. iIntros "C". iExists fv0. by iFrame "C". }
    { intros fv0. iIntros "(%y & %Hy & %Hm & B)".
      rewrite /rbytes -gcont_c_ex gcont_erase. iDestruct "B" as (fv1 Hfv1 _) "C".
      rewrite Hy in Hfv1. injection Hfv1 as <-. by rewrite /ty_vmty Hm. }
    { done. }
    { intros v. iApply vbytes_own_zst; [by rewrite ty_vsize_sized|].
      rewrite -/(rbytes _ v l') rbytes_sized cell_points_to_cbytes. done. }
    { done. }
    { iIntros "!>" (y' d' g') "[Pt Gho]". iDestruct "Pt" as (γ' fv0 Hfv0 _) "[Hp2 B]".
      iDestruct (gcell_pers_agree with "[$Hreg $GI //] Hp2") as %[<- Hm'].
      rewrite gcell_perm_nz; [|by rewrite -mty_size_erase -Hm' mty_size_erase].
      iModIntro. iExists fv0. by iFrame. }
    { iIntros "!>" (y' d' g' fv0 Hfv0 Hpm') "[B Gho]". iFrame "Gho". iExists γ, fv0.
      iSplit; [done|]. iSplit; [iPureIntro; by eapply cell_id_pmeta_eq|].
      have Hvm' : ty_vmty ty y' = ty_vmty ty x by rewrite /ty_vmty Hpm'.
      rewrite Hvm' gcell_perm_nz //. by iFrame "Hreg GI B". }
    { iApply lft_incl_refl. }
    iModIntro. iExists ζi, ζidx. by iFrame.
  Qed.

  (** Opening a unique borrow: the borrow is opened with [G1], its payload run with [G2],
      and it can be closed with new contents [y]. *)
  Lemma uniq_body_open {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) l x ξi d g idx tid G1 G2 :
    Timeless G1 → Timeless G2 →
    llft_ctx -∗ uniq_ctx -∗ (G1 &&{↑NllftG}&&> @[κ]) -∗ (G2 &&{↑NllftG}&&> @[κ]) -∗
    κ ⊑ ty_lft ty -∗ uniq_body ty x ξi d g idx κ tid l -∗ G1 -∗ G2 -∗ £1 -∗
    |={⊤ ∖ ↑advN}=> G2 ∗ ⧗1 ∗ ⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ cbytes ty x l ∗
      (∀ y d1 g1, ▷ (⧖(S d1 `max` g1) ∗ ty.(ty_gho_own) y d1 g1 tid ∗ cbytes ty y l) -∗ ⧗1
        ={↑Nllft}=∗ uniq_body ty y ξi d1 g1 idx κ tid l ∗ G1).
  Proof.
    iIntros (??) "#LFT #UNIQ #Gκ1 #Gκ2 #Incl Body G1 G2 £".
    iMod (uniq_body_acc with "LFT UNIQ Gκ1 Body G1") as "(Pay & ⧗ & Close)"; [solve_ndisj|].
    iMod (uniq_payload_force with "[] G2 £ Pay") as "(G2 & ⧖ & Gho & Bytes)"; [solve_lazyE| |].
    { iApply (guards_transitive with "Gκ2 Incl"). }
    iModIntro. iFrame "G2 ⧗ ⧖ Gho". iSplitL "Bytes"; [by rewrite rbytes_sized|].
    iIntros (y d1 g1) "H ⧗". iApply ("Close" with "[%] [H] ⧗"); [apply syn_pmeta_eq_sized|]. by rewrite rbytes_sized.
  Qed.
End pcell_lend.

(** * Atomic accesses through a cell

At the MiniRust type of the contents (no mixed-size accesses), for contents without cells
([NoCell]; for a load it follows from [Copy]: a copy would duplicate the cells; for a store
and a compare-and-exchange, the GMB-level writes [wp_gcont_store_sc_sub] and
[wp_gcont_mcas_sub] replace a plain value by a plain value, since the old cells would have
to be forgotten, and the new ones put in place, through the registry within the atomic
step). A load needs shared references to the cell
and to its permission ((L2)); a store and a compare-and-exchange need a unique borrow of the
permission: the contents are lent ([pcell_lend_uniq]), accessed through the unique borrow of
the contents, which is resolved. *)
Section pcell_atomics.
  Context `{!typeG Σ}.

  Lemma naN_NllftG : naN = NllftG.
  Proof. done. Qed.

  Lemma type_pcell_load_sc_instr {𝔄} κ (ty: type 𝔄) p q E L I :
    Copy ty → lctx_lft_alive E L κ → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I
      +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &shr{κ} (cell_points_to_ty ty)]
      (Load ScOrd (ty_mty ty) p)
      (λ v, +[v ◁ᵥ ty]) (λ post '-[(_, g); (_, (g', x))], λ mask π, g = g' ∧ post -[x] mask π).
  Proof.
    intros Hcopy0. assert (NoCell 𝔄) by exact (copy_nocell ty). revert Hcopy0.
    iIntros (? Alv Alvty tid post mask iκs [[l g] [[l' [g' x]] []]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q #Own']".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own". iDestruct (shr_ty_gho_valid with "Own") as %Hvo.
    inv_ptr_val Hw. cbn [of_val].
    destruct d as [|d0]; [done|]. destruct dq as [|dq0]; [done|].
    have Hm := ty_mty_wf ty.
    iDestruct "Own" as "(_ & _ & #Gp & _ & _)". iDestruct "Own'" as "(_ & _ & _ & [#Pt #TyShr])".
    iEval (rewrite shr_ty_own_sized) in "Gp".
    iEval (rewrite cell_shr_sized) in "Pt". iDestruct "Pt" as (γ fv Hfv Hid) "[#Hp #Gb]".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iDestruct (Alvty with "LCNT L E") as "#Alvty".
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    set D := S d0 `max` S dq0.
    iAssert (⧖D)%I as "#⧖D"; [rewrite persistent_time_receipt_sep; by iFrame "⧖ ⧖q"|].
    iApply (wp_persistent_time_receipt with "TIME ⧖D"); [done|]. iIntros "£ #⧖S".
    iDestruct (lc_weaken ((S dq0 + 1) + (D + 1) + (S d0 + 1) + S (S dq0)) with "£")
      as "[[[£1 £2] £3] £c]"; [rewrite /advance_credits; nia|].
    iDestruct (copy_shr with "TyShr") as "#GOwn".
    iDestruct (guards_transitive_right with "Gκ GOwn") as "GO".
    iAssert (|={⊤ ∖ ↑advN}=> fractional.half γh ∗ ty.(ty_gho_own) x dq0 (S dq0) tid)%I
      with "[H1 £1]" as ">[H1 #Gho]".
    { iMod (guards_open_later with "GO H1") as "Open"; [solve_ndisj|].
      iMod (lc_fupd_elim_laterN with "£1 Open") as ">[#Gho Close]".
      iMod ("Close" with "Gho") as "$". by iModIntro. }
    iDestruct (bytes_grd_trans_r with "Gκ Gp") as "G1".
    iMod (bytes_grd_aligned with "G1 H1 £3") as "[H1 %Hal]"; [solve_ndisj|].
    have Hal0 := Hal. rewrite (pcell_align ty) in Hal0.
    iDestruct (guard_pcell_mr _ _ (syn_wlm 𝔄) l g γ with "[] [G1]") as "Ga";
      [by rewrite (pcell_vmty_sized ty) gcell_pers_erase|by rewrite vbytes_grd_sized|].
    iEval (rewrite (pcell_vmty_sized ty) gcell_mr_erase) in "Ga".
    iDestruct (guards_transitive_right with "Gκ Gb") as "Gb'".
    iDestruct (lguards_weaken_later _ _ _ _ (D + 1) with "Ga") as "GaD"; [lia|].
    iDestruct (lguards_weaken_later _ _ _ _ (D + 1) with "Gb'") as "GbD"; [lia|].
    iDestruct (gcell_perm_guards with "GaD GbD") as "[GaD' GbD']".
    rewrite ty_fval_nocell // in Hfv. apply fmap_Some in Hfv as (v & Hv & ->).
    iDestruct "Hp" as "(_ & #GI & _)".
    have -> : (MLit $ VPtr l) = (MLit $ VPtr (l +ₗ 0%nat)) by rewrite shift_thin_ptr_0_nat.
    iDestruct (ty_check_upd_val ty (⊤ ∖ ↑advN) x dq0 (S dq0) tid (fractional.half γh) v
      with "LFT [] H2 £c Gho") as "Chk"; [solve_ndisj|done| |].
    { iIntros (_). iApply (guards_transitive with "Gh Alvty"). }
    iApply wp_fupd.
    iApply (wp_gcell_load_sc_shared_thin_ptr _ γ l (ty_mty ty) (fv_lift v) 0 (ty_mty ty) v
      (fractional.half γh) (D + 1) _ with "[H1 £2 Chk]");
      [solve_ndisj|done|by rewrite shift_thin_ptr_0_nat|apply fv_sub_here|..].
    { rewrite naN_NllftG. iFrame "GI GaD' GbD' H1 £2 Chk". }
    iIntros "!> (H1 & H2 & _)".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iExists -[x]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). by intros π [_ ?]. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. iSplit; [done|]. iFrame "⧖D".
    iDestruct (ty_gho_own_depth_mono _ dq0 (S dq0) D D with "Gho") as "[$ _]"; lia.
  Qed.

  (** The common part of a store and a compare-and-exchange: the lend of the contents, and
      the opening of the unique borrow of the contents. *)
  Lemma pcell_lend_open {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) l g d0 l' x ξi di gi ξidx dq dq' tid G1 G2 :
    Timeless G1 → Timeless G2 →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (&shr{κ} (pcell_ty (syn_wlm 𝔄))).(ty_gho_own) (l, g) (S d0) (S d0) tid -∗
    (&uniq{κ} (cell_points_to_ty ty)).(ty_gho_own) (l', (g, x), ξi, di, gi, ξidx) dq dq' tid -∗
    (G1 &&{↑NllftG}&&> @[κ]) -∗ (G2 &&{↑NllftG}&&> @[κ]) -∗ G1 -∗ G2 -∗
    £ ((S d0 + 1) + (5 + (S d0 + 1) + (1 + (S d0 + 1)) + (S d0 + 1)) + 1) -∗
    |={⊤ ∖ ↑advN}=> ∃ ζi ζidx,
      ⟨π, (π (uniq_prvar (𝔄:=trackedₛ (pcellₛ (syn_wlm 𝔄) * 𝔄)) (g, x) ξi)).1 = (g, (π (uniq_prvar x ζi)).1)⟩ ∗
      (κ ⊑ ty_lft ty) ∗ G2 ∗ ⧗1 ∗ ⧖(S di `max` gi) ∗ ty.(ty_gho_own) x di gi tid ∗ cbytes ty x l ∗
      (∀ y d1 g1, ▷ (⧖(S d1 `max` g1) ∗ ty.(ty_gho_own) y d1 g1 tid ∗ cbytes ty y l) -∗ ⧗1
        ={↑Nllft}=∗ uniq_body ty y ζi d1 g1 ζidx κ tid l ∗ G1).
  Proof.
    iIntros (??) "#LFT #PROPH #UNIQ #Own Uniq #Gκ1 #Gκ2 G1 G2 [[£p £l] £o]".
    have Hm := ty_mty_wf ty.
    iDestruct "Own" as "(_ & _ & #Gp & _ & #Pers)". iEval (rewrite shr_ty_own_sized) in "Gp".
    iDestruct "Uniq" as "(#Incl & _ & _ & _ & Body)".
    iDestruct (lc_weaken 1 with "£p") as "£p"; [lia|].
    iMod (lc_fupd_elim_later with "£p Pers") as "Pers'".
    iAssert ((pcell_ty (syn_wlm 𝔄)).(ty_gho_pers) g d0 (S d0) tid)%I with "[Pers']" as "Pers'";
      [iExact "Pers'"|].
    iEval (rewrite pcell_ty_pers //) in "Pers'". iDestruct "Pers'" as "[(%γ & #Hp & %Hs) _]".
    have Hid := cell_id_of_sized g x Hs.
    iEval (rewrite (pcell_vmty_sized ty) gcell_pers_erase -(ty_vmty_sized ty x)) in "Hp".
    iEval (rewrite -vbytes_grd_sized) in "Gp".
    iMod (pcell_lend_uniq ty κ l g γ (S d0 + 1) l' x ξi di gi ξidx tid with
      "LFT PROPH UNIQ Hp Gp Incl Gκ1 G1 £l Body") as (ζi ζidx) "(#Obsl & Body & G1)";
      [first [apply _|solve_lazyE|solve_ndisj|exact Hid]..|].
    iMod (uniq_body_open κ ty with "LFT UNIQ Gκ1 Gκ2 Incl Body G1 G2 £o") as "Open".
    iModIntro. iExists ζi, ζidx. by iFrame "Obsl Incl Open".
  Qed.

  Lemma type_pcell_store_sc_instr {𝔄} `{!NoCell 𝔄} κ (ty: type 𝔄) p q r E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty); r ◁ᵥ ty]
      (Store ScOrd (ty_mty ty) p r) (λ _, +[])
      (λ post '-[(_, g); bor; y], λ mask π,
        let '(_, (g', _), _, _, _, _) := bor in g = g' ∧
        (uniq_bor_future bor π = (g, vπ y π) → post -[] mask π)).
  Proof.
    iIntros (Alv tid post mask iκs [[l g] [[[[[[l' [g' x]] ξi] di] gi] ξidx] [y []]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p & q & r & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own". iDestruct (shr_ty_gho_valid with "Own") as %Hvo.
    inv_ptr_val Hw. cbn [of_val].
    wp_bind r. iApply (wp_val with "r"). iIntros (v dy Hr Hv) "#⧖y Gy".
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q Uniq]".
    destruct d as [|d0]; [done|].
    have Hm := ty_mty_wf ty.
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 1 with "⧗") as "[⧗a ⧗b]".
    set D := S d0 `max` dy.
    iAssert (⧖D)%I as "#⧖D"; [rewrite persistent_time_receipt_sep; by iFrame "⧖ ⧖y"|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖D") as "[#⧖D1 £]";
      [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖D1") as "[#⧖D2 _]";
      [solve_ndisj|].
    iDestruct (lc_weaken (((S d0 + 1) + (5 + (S d0 + 1) + (1 + (S d0 + 1)) + (S d0 + 1)) + 1)) with "£")
      as "£"; [rewrite /advance_credits; lia|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (pcell_lend_open with "LFT PROPH UNIQ Own Uniq Gκ Gκ H1 H2 £")
      as (ζi ζidx) "(#Obsl & #Incl & H2 & ⧗s & _ & _ & Bytes & Close)".
    iDestruct (bytes_own_val with "Bytes") as %[vx Hvx].
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    rewrite /cbytes (bytes_own_gcont _ _ _ (fv_lift vx)); [|done|by rewrite ty_fval_nocell // Hvx].
    have -> : (MLit $ VPtr l) = (MLit $ VPtr (l +ₗ 0%nat)) by rewrite shift_thin_ptr_0_nat.
    iApply (wp_gcont_store_sc_sub _ l _ _ 0 _ vx v (fv_lift v) with "Bytes");
      [solve_ndisj|done|by rewrite shift_thin_ptr_0_nat|by eapply ty_val_wf|apply fv_repl_here|].
    iIntros "!> Bytes".
    iMod (fupd_mask_subseteq (↑Nllft)) as "Hback"; [solve_ndisj|].
    iMod ("Close" $! y D D with "[Gy Bytes] ⧗s") as "[UB H1]".
    { iNext. iSplitR.
      { iApply (persistent_time_receipt_mono with "⧖D2"). lia. }
      iSplitL "Gy"; [by iDestruct (ty_gho_own_depth_mono _ dy dy D D with "Gy") as "[$ _]"; lia|].
      rewrite /cbytes (bytes_own_gcont _ _ _ (fv_lift v)) //. by rewrite ty_fval_nocell // Hv. }
    iMod "Hback" as "_".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
    iMod (resolve_uniq_body ty y with
      "LFT LCNT PROPH UNIQ TIME Incl E [] L [] UB") as "[#Hrslv [L _]]"; [done|solve_ndisj|by rewrite ty_vvalid_sized /ty_bsize -(pcell_size ty)| | |].
    { iApply guards_refl. }
    { iApply (persistent_time_receipt_mono with "⧖D2"). lia. }
    iModIntro. iExists -[]. iFrame "L". iSplit; [done|].
    iCombine "Hrslv Obsl Obs" as "Obs2". iApply (proph_obs_impl with "Obs2").
    intros π (Hres & Hl & _ & Hpost). apply Hpost. rewrite /uniq_bor_future /=.
    rewrite Hl. f_equal.
    etrans; [apply (uniq_prvar_app_irrel x y ζi π)|]. by rewrite Hres.
  Qed.

  Lemma type_pcell_mcas_instr {𝔄} `{!NoCell 𝔄} κ (ty: type 𝔄) p q r1 r2 E L I :
    lctx_lft_alive E L κ → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I
      +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty);
        r1 ◁ᵥ ty; r2 ◁ᵥ ty]
      (MCAS (ty_mty ty) p r1 r2) (λ v, +[v ◁ᵥ bool_ty])
      (λ post '-[(_, g); bor; y1; y2], λ mask π,
        let '(_, (g', x), _, _, _, _) := bor in g = g' ∧
        if bool_decide (ty.(ty_val) x = ty.(ty_val) y1)
        then uniq_bor_future bor π = (g, vπ y2 π) → post -[true] mask π
        else uniq_bor_future bor π = (g, vπ x π) → post -[false] mask π).
  Proof.
    iIntros (Alv Alvty tid post mask iκs [[l g] [[[[[[l' [g' x]] ξi] di] gi] ξidx] [y1 [y2 []]]]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p & q & r1 & r2 & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (Alv with "LCNT L E") as "#Alv".
    wp_bind p. iApply (wp_val with "p"). iIntros (w d Hp Hw) "#⧖ #Own". iDestruct (shr_ty_gho_valid with "Own") as %Hvo.
    inv_ptr_val Hw. cbn [of_val].
    wp_bind r1. iApply (wp_val with "r1"). iIntros (v1 d1 Hr1 Hv1) "_ _".
    wp_bind r2. iApply (wp_val with "r2"). iIntros (v2 dy Hr2 Hv2) "#⧖y Gy".
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q Uniq]".
    destruct d as [|d0]; [done|].
    have Hm := ty_mty_wf ty.
    iApply wp_fupd.
    set D := S d0 `max` dy.
    iAssert (⧖D)%I as "#⧖D"; [rewrite persistent_time_receipt_sep; by iFrame "⧖ ⧖y"|].
    iDestruct (Alvty with "LCNT L E") as "#Alvty".
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖D"); [solve_ndisj|]. iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗a ⧗b]".
    iDestruct (cumulative_time_receipt_sep 1 D with "⧗b") as "[⧗b ⧗c]".
    iEval (rewrite (_ : D = (1 + (D - 1))%nat); [|lia]) in "⧗c".
    iDestruct (cumulative_time_receipt_sep with "⧗c") as "[⧗c _]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖D") as "[#⧖D1 £]";
      [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖D1") as "[#⧖D2 _]";
      [solve_ndisj|].
    iDestruct (lc_weaken (((S d0 + 1) + (5 + (S d0 + 1) + (1 + (S d0 + 1)) + (S d0 + 1)) + 1)) with "£")
      as "£"; [rewrite /advance_credits; lia|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Gh & #Gκ & #Back)"; [solve_ndisj|].
    iMod (pcell_lend_open with "LFT PROPH UNIQ Own Uniq Gκ Gκ H1 H2 £")
      as (ζi ζidx) "(#Obsl & #Incl & H2 & ⧗s & #⧖x & Gx & Bytes & Close)".
    iDestruct (bytes_own_val with "Bytes") as %[vx Hvx].
    iDestruct (bytes_own_aligned with "Bytes") as %Hal.
    rewrite /cbytes (bytes_own_gcont _ _ _ (fv_lift vx)); [|done|by rewrite ty_fval_nocell // Hvx].
    have -> : (MLit $ VPtr l) = (MLit $ VPtr (l +ₗ 0%nat)) by rewrite shift_thin_ptr_0_nat.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖x") as "[_ £c]";
      [solve_ndisj|].
    iDestruct (lc_weaken (S gi) with "£c") as "£c"; [rewrite /advance_credits; nia|].
    iDestruct (ty_check_upd_val ty (⊤ ∖ ↑advN) x di gi tid (fractional.half γh) vx
      with "LFT [] H2 £c Gx") as "Chk"; [solve_ndisj|done| |].
    { iIntros (_). iApply (guards_transitive with "Gh Alvty"). }
    iApply (wp_gcont_mcas_sub _ l _ _ 0 _ vx v1 v2 (fv_lift v2) True%I with "[$Bytes $Chk]");
      [solve_ndisj|done|by rewrite shift_thin_ptr_0_nat|by eapply ty_val_wf|apply fv_repl_here|].
    iIntros "!>" (b) "[[[[-> %Heq] Bytes]|[[-> %Hne] Bytes]] [H2 Gx]]".
    - subst v1.
      iMod (fupd_mask_subseteq (↑Nllft)) as "Hback"; [solve_ndisj|].
      iMod ("Close" $! y2 D D with "[Gy Bytes] ⧗s") as "[UB H1]".
      { iNext. iSplitR.
        { iApply (persistent_time_receipt_mono with "⧖D2"). lia. }
        iSplitL "Gy"; [by iDestruct (ty_gho_own_depth_mono _ dy dy D D with "Gy") as "[$ _]"; lia|].
        rewrite /cbytes (bytes_own_gcont _ _ _ (fv_lift v2)) //. by rewrite ty_fval_nocell // Hv2. }
      iMod "Hback" as "_".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
      iMod (resolve_uniq_body ty y2 with
        "LFT LCNT PROPH UNIQ TIME Incl E [] L [] UB") as "[#Hrslv [L _]]"; [done|solve_ndisj|by rewrite ty_vvalid_sized /ty_bsize -(pcell_size ty)| | |].
      { iApply guards_refl. }
      { iApply (persistent_time_receipt_mono with "⧖D2"). lia. }
      iModIntro. iExists -[true]. iFrame "L". iSplitR.
      { iSplit; [|done]. rewrite tctx_val_val. iExists D. iSplit; [done|]. by iFrame "⧖D". }
      iCombine "Hrslv Obsl Obs" as "Obs2". iApply (proph_obs_impl with "Obs2").
      intros π (Hres & Hl & _ & Hpost). rewrite bool_decide_eq_true_2 in Hpost; [|by rewrite Hvx Hv1].
      apply Hpost. rewrite /uniq_bor_future /= Hl. f_equal.
      etrans; [apply (uniq_prvar_app_irrel x y2 ζi π)|]. by rewrite Hres.
    - iMod (fupd_mask_subseteq (↑Nllft)) as "Hback"; [solve_ndisj|].
      iMod ("Close" $! x di gi with "[Gx Bytes] ⧗s") as "[UB H1]".
      { iNext. iFrame "⧖x Gx". by rewrite /cbytes (bytes_own_gcont _ _ _ (fv_lift vx)); [|done|by rewrite ty_fval_nocell // Hvx]. }
      iMod "Hback" as "_".
      iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
      iMod (resolve_uniq_body ty x with
        "LFT LCNT PROPH UNIQ TIME Incl E [] L ⧖x UB") as "[#Hrslv [L _]]"; [done|solve_ndisj|by rewrite ty_vvalid_sized /ty_bsize -(pcell_size ty)| |].
      { iApply guards_refl. }
      iModIntro. iExists -[false]. iFrame "L". iSplitR.
      { iSplit; [|done]. rewrite tctx_val_val. iExists D. iSplit; [done|]. by iFrame "⧖D". }
      iCombine "Hrslv Obsl Obs" as "Obs2". iApply (proph_obs_impl with "Obs2").
      intros π (Hres & Hl & _ & Hpost). rewrite bool_decide_eq_false_2 in Hpost; last first.
      { rewrite Hvx Hv1. congruence. }
      apply Hpost. rewrite /uniq_bor_future /= Hl. by rewrite Hres.
  Qed.
End pcell_atomics.
