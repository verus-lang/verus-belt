(** * Sharing compound places (see [design_docs/shrblocked-lty.md], §3)

  - The shared view of a struct is the separating conjunction of the shared views of its
    fields and a guard of its padding ([shr_view_struct]), for sized fields (the guards of
    their bytes combine, [bytes_grd_struct] of [bytes_comb.v]).
  - The compound share ([lty_shrok] of [place_share.v]): a sized compound place below no
    shared reference and no resolved unique borrow, in [Owned] mode or at the whole referent of
    a unique borrow (in its body, [vroot_bacc_cpd] of [place_read.v]), is shared as a whole at
    [α], after one program step for each of its unblocked leaves, shared references and nodes
    ([lty_scnt]: the receipts and credits of what it lends), and becomes [ShrBlocked lt α].
    The share is computed at the byte tree of the node ([shrin_share]): its unblocked leaves
    and shared references are lent to [α], its shared-blocked parts (at [β ⊒ α]) are shared
    again from their shared views, its paddings, the rests of its enums and unions and the
    pointer cells of its boxes are lent to [α]; the inheritance gives back the node at the same
    tree. The parts are shared in parallel ([share_par]), so the credits needed do not depend
    on their number. The rules are [type_share_vplace_noshr_comp] (the exact value) and
    [type_share_place_comp_instr] (at a sized hole a shared value related to the value of the
    place by [prfn_sval]: the depths and indices of the nested unique borrows are those of their
    bodies; at a fat hole the value of the place). The share gives a guard of the frozen bytes of the node at the bytes of its tree
    ([node_xsview]), so the chunks of an unfolded union are the current bytes of its field.
  - The compound unblock ([unblock_tctx_vplace_comp], for [type_endlft]): after [α], the
    parts of a place shared-blocked at [α] are given back at once ([lty_cunblk]), on an owned
    path or below a unique borrow (also the whole referent of the borrow); for one
    shared-blocked place [unblock_tctx_vplace_shr_deep]. *)

From stdpp Require Import finite.
From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor place_pshr place_share.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout bytes_exact bytes_comb value_ctx place_shr place_puniq struct lty_wf place_res_view place_res_ops place_slice slice_ty slice_uniq_place place_read pctx_tree.
From lrust.lifetime Require Import lifetime_full.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics factoring_props.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * The compound share: the interpretation *)

Section shrin_share.
  Context `{!typeG Σ}.

  (** A process sharing at [α] in [n] steps, given a guard of [@[α]] (as [ty_share]). *)
  Definition shr_proc (F: coPset) (α: lft) (n: nat) (S: iProp Σ) : iProp Σ :=
    ∀ H, ⌜Timeless H⌝ -∗ (H &&{↑NllftG}&&> @[α]) -∗ H ={F}=∗ |={F}▷=>^n |={F}=> H ∗ S.

  Lemma shr_proc_intro F α n S : S -∗ shr_proc F α n S.
  Proof.
    iIntros "S %Hp _ _ H !>". iApply step_fupdN_intro; [done|]. iIntros "!> !>". iFrame.
  Qed.

  Lemma shr_proc_wand F α n S S' : shr_proc F α n S -∗ (S ={F}=∗ S') -∗ shr_proc F α n S'.
  Proof.
    iIntros "P W %Hp %Ht #G H". iMod ("P" with "[//] G H") as "P". iModIntro.
    iApply (step_fupdN_wand with "P"). iIntros ">[$ S]". by iApply "W".
  Qed.

  Lemma shr_proc_sep F α n S1 S2 :
    ↑NllftG ⊆ F → shr_proc F α n S1 -∗ shr_proc F α n S2 -∗ shr_proc F α n (S1 ∗ S2).
  Proof.
    iIntros (?) "P1 P2 %Hp %Ht #G H".
    iApply (share_par with "G H [P1] [P2]"); [done|..].
    - iIntros (H1 ?) "#G1 H1". by iApply ("P1" with "[//] G1 H1").
    - iIntros (H2 ?) "#G2 H2". by iApply ("P2" with "[//] G2 H2").
  Qed.

  (** Sharing the elements of a list of places in parallel. *)
  Lemma big_sepL_shr_proc {A} F α m d (Φ Ψ: nat → A → iProp Σ) (ys: list A) :
    ↑NllftG ⊆ F →
    ([∗ list] j ↦ y ∈ ys, Φ j y ={F}=∗ |={F}▷=>^m shr_proc F α d (Ψ j y)) -∗
    ([∗ list] j ↦ y ∈ ys, Φ j y) ={F}=∗ |={F}▷=>^m shr_proc F α d ([∗ list] j ↦ y ∈ ys, Ψ j y).
  Proof.
    intros HF. induction ys as [|y ys IH] in Φ, Ψ |- *; simpl.
    - iIntros "_ _ !>". iApply step_fupdN_intro; [done|]. iNext. by iApply shr_proc_intro.
    - iIntros "[W Ws] [P Ps]". iMod ("W" with "P") as "P".
      iMod (IH (λ j, Φ (S j)) (λ j, Ψ (S j)) with "Ws Ps") as "Ps". iModIntro.
      iCombine "P Ps" as "PPs". iApply (step_fupdN_wand with "PPs"). iIntros "[P Ps]".
      by iApply (shr_proc_sep with "P Ps").
  Qed.

  (** Sharing the elements of two lists of the same length in parallel. *)
  Lemma big_sepL2_shr_proc {A B} F α m d (Φ Ψ: nat → A → B → iProp Σ) (xs: list A) (ys: list B) :
    ↑NllftG ⊆ F →
    ([∗ list] j ↦ x; y ∈ xs; ys, Φ j x y ={F}=∗ |={F}▷=>^m shr_proc F α d (Ψ j x y)) -∗
    ([∗ list] j ↦ x; y ∈ xs; ys, Φ j x y) ={F}=∗
      |={F}▷=>^m shr_proc F α d ([∗ list] j ↦ x; y ∈ xs; ys, Ψ j x y).
  Proof.
    intros HF. iIntros "W P". iDestruct (big_sepL2_length with "P") as %Hl.
    rewrite !big_sepL2_alt. iDestruct "W" as "[_ W]". iDestruct "P" as "[_ P]".
    iMod (big_sepL_shr_proc _ α m d (λ j xy, Φ j xy.1 xy.2) (λ j xy, Ψ j xy.1 xy.2)
      with "W P") as "P"; [done|].
    iModIntro. iApply (step_fupdN_wand with "P"). iIntros "P".
    iApply (shr_proc_wand with "P"). iIntros "P !>". rewrite big_sepL2_alt. iSplit; [by iPureIntro|done].
  Qed.

  (** A guard of the frozen bytes [fbs] of the value [y] of a node, with one later (that of a
      borrow turned into a guard): for a slice node, of each element, at the bytes of the
      element ([fbs] is their concatenation). *)
  Definition node_xgrd {𝔄} (κ: lft) : type 𝔄 → ~~𝔄 → thin_ptr → list fbyte → iProp Σ :=
    match 𝔄 as 𝔄' return type 𝔄' → ~~𝔄' → thin_ptr → list fbyte → iProp Σ with
    | sliceₛ 𝔄e => λ T ys l fbs, (∃ fbss, ⌜fbs = concat fbss ∧
        Forall (λ fb, length fb = syn_bsize 𝔄e) fbss⌝ ∗ □ ∀ ty, ⌜T = slice_ty ty⌝ → ⌜syn_sized 𝔄e⌝ →
        [∗ list] j ↦ y; fb ∈ ys; fbss,
          bytes_xgrd (llft_alive κ) (↑NllftG) 1 ty (l +ₗ (j * syn_bsize 𝔄e)%nat) y fb)%I
    | _ => λ T y l fbs, vbytes_xgrd (llft_alive κ) (↑NllftG) 1 T l y fbs
    end.

  Global Instance node_xgrd_persistent {𝔄} κ (T: type 𝔄) y l fbs :
    Persistent (node_xgrd κ T y l fbs).
  Proof. destruct 𝔄; apply _. Qed.

  Lemma node_xgrd_sized {𝔄} `{!Sized 𝔄} κ (T: type 𝔄) y l fbs :
    node_xgrd κ T y l fbs ⊣⊢ bytes_xgrd (llft_alive κ) (↑NllftG) 1 T l y fbs.
  Proof.
    rename select (Sized _) into Hs. destruct 𝔄; try (by rewrite /= vbytes_xgrd_sized).
    exfalso. by eapply syn_sized_slice.
  Qed.

  (** The shared view of a node at a byte tree [tπ] and the guard of its frozen bytes, which are
      the bytes of the tree, at a value of its refinement as it is in memory. *)
  Definition node_xsview {𝔄} (κ: lft) (T: type 𝔄) (r: prfn 𝔄) (tπ: proph btree) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ y fbs, ⌜prfn_sval r y⌝ ∗ ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ node_view κ T y d g tid l ∗
      node_xgrd κ T y l fbs.

  (** The value shared of an exactly shareable place of [lty_ushapeb] is its value. *)
  Lemma lty_rfn_sval_exact_u {𝔄} (lt: lty 𝔄) :
    lty_shrin lt → syn_sized 𝔄 ∨ lty_ushapeb lt = true → (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
    ∀ x ζm q y, prfn_sval (lty_rfn lt x ζm q) y → y = x.
  Proof.
    intros Hs [Hz|Hu] He; [by apply lty_rfn_sval_exact; [|left|]|].
    destruct lt; simpl in Hu; try done;
      try (apply lty_rfn_sval_exact; [done|right; by apply lty_sshapeb_sshape|done]).
    destruct u; [|done]. by apply lty_rfn_sval_exact_tstruct.
  Qed.

  (** The metadata of a structured refinement of a slice is that of its denotations. *)
  Lemma prfn_fmeta_slice {𝔅} (es: list (prfn 𝔅)) : prfn_fmeta (𝔄:=sliceₛ 𝔅) (inr es).
  Proof. intros π. by rewrite prfn_pmeta_slice /= length_fmap. Qed.

  Lemma lty_rfn_fmeta_sshape {𝔅} (lt: lty (sliceₛ 𝔅)) x ζm q :
    lty_sshape lt → prfn_fmeta (lty_rfn lt x ζm q).
  Proof. intros Hs. rewrite (lty_rfn_sshape lt) //. apply prfn_fmeta_slice. Qed.

  (** The bytes of the tree of the elements of a slice, at element trees of constant bytes. *)
  Lemma elems_tree_bytes_const {A} (xs: list A) (tπs: list (proph btree)) sz π :
    length xs = length tπs →
    (∀ k x tπ', xs !! k = Some x → tπs !! k = Some tπ' →
      (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ' inhabitant)) ∧ length (bt_bytes (tπ' inhabitant)) = sz) →
    bt_bytes (elems_tree tπs π) = concat ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs).
  Proof.
    intros Hl H. rewrite /elems_tree /bt_concat /= -list_fmap_compose. f_equal.
    apply list_eq=> k. rewrite !list_lookup_fmap. destruct (tπs !! k) as [tπ'|] eqn:Hk; [|done].
    simpl. f_equal. destruct (lookup_lt_is_Some_2 xs k) as [x Hx]; [rewrite Hl; by eapply lookup_lt_Some|].
    by apply (H k x tπ').
  Qed.

  Lemma elems_tree_bytes_len {A} (xs: list A) (tπs: list (proph btree)) sz :
    length xs = length tπs →
    (∀ k x tπ', xs !! k = Some x → tπs !! k = Some tπ' →
      (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ' inhabitant)) ∧ length (bt_bytes (tπ' inhabitant)) = sz) →
    Forall (λ fb, length fb = sz) ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs).
  Proof.
    intros Hl H. apply Forall_fmap, Forall_lookup=> k tπ' Hk.
    destruct (lookup_lt_is_Some_2 xs k) as [x Hx]; [rewrite Hl; by eapply lookup_lt_Some|].
    by apply (H k x tπ').
  Qed.

  (** For an unsized place, the guard of the shared view kept by a shared-blocked node may be at
      any frozen bytes ([shr_zsview]). *)
  Lemma shr_zsview_unsized {𝔄} κ (ty: type 𝔄) r tπ d g tid l :
    ¬ syn_sized 𝔄 →
    (∃ y, ⌜prfn_sval r y⌝ ∗ shr_view κ ty y d g tid l ∗ vbytes_grd (llft_alive κ) (↑NllftG) 1 ty l y) ⊢
      shr_zsview κ ty r tπ d g tid l.
  Proof.
    iIntros (Hz) "(%y & % & V & % & %fbs & G)". iExists y, fbs. iSplit; [done|].
    iSplit; [iPureIntro; by intros ?|]. iFrame "V". by iSplit.
  Qed.

  (** The guards of the elements of a slice node. *)
  Lemma node_xgrd_slice_elems {𝔅} κ (T: type (sliceₛ 𝔅)) (ty: type 𝔅) (ys: list (~~𝔅)) l fbs :
    T = slice_ty ty → syn_sized 𝔅 → node_xgrd κ T ys l fbs ⊢
      [∗ list] j ↦ y ∈ ys, bytes_grd (llft_alive κ) (↑NllftG) 1 ty (l +ₗ (j * syn_bsize 𝔅)%nat) y.
  Proof.
    iIntros (HT Hz) "(%fbss & _ & #G)". iDestruct ("G" $! ty with "[//] [//]") as "Gs".
    iDestruct (big_sepL2_impl _ (λ j y _, bytes_grd (llft_alive κ) (↑NllftG) 1 ty
      (l +ₗ (j * syn_bsize 𝔅)%nat) y) with "Gs []") as "Gs'".
    { iIntros "!>" (j y fb _ _) "Gj". by iApply bytes_xgrd_grd. }
    rewrite big_sepL2_const_sepL_l. by iDestruct "Gs'" as "[_ $]".
  Qed.

  (** At the pointee of a box, a shareable place does not depend on the flag of a fat
      position. *)
  Lemma ltype_bown_vsized {iv: bool} u {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_shrinb u lt → syn_sized 𝔄 ∨ lty_sshape lt →
    ltype_obown true false true iv lt m p r tπ d g tid l ⊣⊢
      ltype_obown true false false iv lt m p r tπ d g tid l.
  Proof.
    intros Hs [Hz|Hsh]; last first.
    { by rewrite ltype_bown_nonleaf; [|by apply lty_sshape_fatb]. }
    destruct (lty_leafb lt) eqn:Hl; [by apply share_view_leaf_sized|].
    rewrite ltype_bown_nonleaf //. destruct lt; simpl in *; try done.
    by destruct (lty_shrin_struct_sized u _ _ _ Hs Hz) as (-> & _).
  Qed.

  Notation lbown bk iv m := (λ 𝔅 (lt: lty 𝔅), ltype_obownb bk true false false iv lt m).

  (** The share of a place (at [lty_rfn]) in [Owned m] mode at a byte tree [tπ], at a backend
      [bk]: its inheritance gives back the place at the same tree, and its shared view and the
      guard of its frozen bytes in memory (the bytes of [tπ]) at a value of its refinement as it
      is in memory ([node_xsview]). *)
  Definition shrin_share_stmt (F: coPset) (α: lft) {𝔄} (lt: lty 𝔄) : Prop :=
    lty_ushrin lt → syn_sized 𝔄 ∨ lty_sshape lt →
    ∀ bk iv m y ζm q tπ d g tid l, (∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅) →
    ptr_valid_range l (syn_vbsize y) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ lty_cfacts α lt -∗ £(lty_scnt lt) -∗
      ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗
            ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l) ∗
          node_xsview α (lty_fold lt) (lty_rfn lt y ζm q) tπ d g tid l).

  (** The frozen bytes of a leaf at a backend [bk], lent to [α]: the guard of the borrow is
      converted to a guard of the frozen bytes in memory ([guards_bytes_frz_b]); the
      inheritance gives them back at [bk]. *)
  Lemma bkfrz_lend F α bk {𝔄} (ty: type 𝔄) l y fbs :
    ↑Nllft ⊆ F →
    ⊢ llft_ctx -∗ bk_wf bk -∗ bkfrz bk ty l y fbs ={F}=∗
      (@[α] &&{↑NllftG; 1}&&> bytes_frz ty l y fbs) ∗
      ([†α] ={lazyB}=∗ bkfrz bk ty l y fbs).
  Proof.
    iIntros (HF) "#LFT #W Pt".
    iMod (llftl_borrow _ α (bkfrz bk ty l y fbs) with "LFT [Pt]") as "[BorPt InhPt]";
      [done|by iFrame|].
    iMod (llftl_bor_guard with "LFT BorPt") as "#GPt"; [done|].
    iModIntro. iSplitR.
    - iDestruct (lguards_weaken_later _ _ _ _ 1 with "GPt") as "GPt'"; [lia|].
      rewrite bkfrz_b. iApply (guards_bytes_frz_b with "W GPt'"). solve_ndisj.
    - iIntros "#†α". iMod (fupd_mask_mono with "(InhPt †α)") as ">$"; [apply lazyB_Nllft|]. done.
  Qed.

  Local Instance ptr_vcell_atb_timeless bk l l' pm bs : Timeless (ptr_vcell_atb bk l l' pm bs).
  Proof. destruct bk; apply _. Qed.
  Local Instance struct_vpad_atb_timeless bk L u 𝔄l pm l bs :
    Timeless (struct_vpad_atb bk L u 𝔄l pm l bs).
  Proof.
    destruct bk; rewrite /struct_vpad_atb ?/struct_vpad_at ?/pad_own_at /pad_own_atb; destruct u; apply _.
  Qed.
  Local Instance enum_rest_atb_timeless bk EL 𝔅l i l b1 b2 :
    Timeless (enum_rest_atb bk EL 𝔅l i l b1 b2).
  Proof. destruct bk; apply _. Qed.

  (** The pointer cell of a node at a backend [bk], lent to [α], as [bkfrz_lend]
      ([ptr_vcell_atb_grd]). *)
  Lemma ptr_vcell_lend F α bk l l' pm bs :
    ↑Nllft ⊆ F →
    ⊢ llft_ctx -∗ bk_wf bk -∗ ptr_vcell_atb bk l l' pm bs ={F}=∗
      (@[α] &&{↑NllftG; 1}&&> ptr_vcell_at l l' pm bs) ∗
      ([†α] ={lazyB}=∗ ptr_vcell_atb bk l l' pm bs).
  Proof.
    iIntros (HF) "#LFT #W C".
    iMod (llftl_borrow _ α (ptr_vcell_atb bk l l' pm bs) with "LFT [C]") as "[BorC InhC]";
      [done|by iFrame|].
    iMod (llftl_bor_guard with "LFT BorC") as "#GC"; [done|].
    iModIntro. iSplitR.
    - iDestruct (lguards_weaken_later _ _ _ _ 1 with "GC") as "GC'"; [lia|].
      iApply (ptr_vcell_atb_grd with "W GC'"). solve_ndisj.
    - iIntros "#†α". iMod (fupd_mask_mono with "(InhC †α)") as ">$"; [apply lazyB_Nllft|]. done.
  Qed.

  (** An unblocked leaf (also of a shared reference) at a backend [bk]: its bytes and its
      ghost ownership are lent to [α]. The inheritance gives back its ghost ownership under a
      later. *)
  Lemma leaf_bown_share_l F α bk {𝔄} (ty: type 𝔄) m y tπ d g tid l :
    lazyE ⊆ F → syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
    ⊢ llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft ty -∗
      bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn y)) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ ▷ bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn y)) tπ d g tid l) ∗
          ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ ⌜length fbs = syn_bsize 𝔄⌝ ∗
          shr_view α ty y d g tid l ∗ bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l y fbs).
  Proof.
    intros HF Hs Hv. have ? : Sized 𝔄 := Hs.
    have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    iIntros "#LFT #W #InclT (%bπ & %Ht & %x & %fbs & -> & %Hb & Pt & Gho)".
    iDestruct (bkfrz_length with "Pt") as %Hlen.
    iMod (bkfrz_lend _ α with "LFT W Pt") as "[#GPt InhPt]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iNext.
    iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
    iIntros (H ?) "#Gα H".
    iMod (llftl_borrow _ α (ty.(ty_gho_own) y d g tid) with "LFT [Gho]") as "[BorGho InhGho]";
      [done|by iFrame|].
    iMod (ty_share with "LFT InclT Pers Gα H BorGho") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ #Shr]". iModIntro.
    iSplitL.
    - iIntros "#†α".
      iMod ("InhPt" with "†α") as "Pt".
      iMod (fupd_mask_mono with "(InhGho †α)") as "Gho"; [apply lazyB_Nllft|].
      iModIntro. iNext. iExists bπ. iSplitR; [done|]. iExists y, fbs. iSplitR; [done|].
      iSplitR; [done|]. iFrame "Pt". destruct m as [|m]; [done|]. by iNext.
    - iExists fbs. iSplit; [iPureIntro; intros π; by rewrite Ht Hb|]. iSplit; [done|].
      rewrite shr_view_sized. iFrame "Shr". iSplit.
      + iSplit; [by rewrite ty_bsize_eq|]. iExists fbs. iApply (lguards_weaken_later with "GPt"). lia.
      + iSplit; [by rewrite ty_bsize_eq|]. done.
  Qed.

  (** A shared value of an unfolded union: its chunks, and entrywise. *)
  Lemma prfn_sval_union_lookup {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l) (y: ~~(unionₛ UL 𝔄l)) :
    prfn_sval (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) y ↔ y.1 = rc ∧ ∀ j,
      match rs -!! j, y.2 -!! j with
      | Some r, Some z => prfn_sval r z | None, None => True | _, _ => False
      end.
  Proof.
    destruct y as [c ys]. simpl. f_equiv.
    induction 𝔄l as [|𝔅 𝔄l IH] in rs, ys |- *.
    { split; [intros _ j; inv_fin j|done]. }
    destruct rs as [r rs], ys as [z ys]. simpl. rewrite (IH rs ys). split.
    - intros [H0 H1] j. inv_fin j; [done|]. intros j. apply H1.
    - intros H. split; [apply (H 0%fin)|]. intros j. apply (H (FS j)).
  Qed.

  Lemma ultys_cfacts_lookup α {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) j lt :
    lts +!! j = Some lt →
    foldr bi_sep True%I (hcmap (λ _ ol, match ol with Some lt => lty_cfacts α lt | None => True%I end) lts) ⊢
      lty_cfacts α lt.
  Proof.
    induction lts as [|𝔄 𝔄l ol lts IH]; [inv_fin j|]. revert lt. inv_fin j.
    - intros lt Hj. simpl in Hj. subst ol. iIntros "[$ _]".
    - intros j lt Hj. iIntros "[_ H]". by iApply IH.
  Qed.

  (** With a credit for the later of the inheritance. *)
  Lemma leaf_bown_share F α bk {𝔄} (ty: type 𝔄) m y tπ d g tid l :
    lazyE ⊆ F → syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
    ⊢ llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft ty -∗ £1 -∗
      bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn y)) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn y)) tπ d g tid l) ∗
          ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ ⌜length fbs = syn_bsize 𝔄⌝ ∗
          shr_view α ty y d g tid l ∗ bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l y fbs).
  Proof.
    iIntros (HF Hs Hv) "#LFT #W #Hf £ Own".
    iMod (leaf_bown_share_l with "LFT W Hf Own") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
    iApply (shr_proc_wand with "Upd"). iIntros "[Inh $] !> #†α".
    iMod ("Inh" with "†α") as "Own". by iApply (lc_fupd_elim_later with "£ Own").
  Qed.

  (** A resolved leaf: its bytes are lent to [α], and its resolved ownership is shared
      ([ty_share_res]). The inheritance gives back the resolved ownership under a later, which
      costs a credit for [m = 0]. *)
  Lemma res_bleaf_share F α bk {𝔄} (ty: type 𝔄) m y tπ d g tid l :
    lazyE ⊆ F → syn_sized 𝔄 → ptr_valid_range l (syn_bsize 𝔄) →
    ⊢ llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft ty -∗ £1 -∗
      res_bleafb bk m ty (inl (PlaceIn y)) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ res_bleafb bk m ty (inl (PlaceIn y)) tπ d g tid l) ∗
          ∃ fbs, ⌜∀ π, bt_bytes (tπ π) = fbs⌝ ∗ ⌜length fbs = syn_bsize 𝔄⌝ ∗
          shr_view α ty y d g tid l ∗ bytes_xgrd (llft_alive α) (↑NllftG) 1 ty l y fbs).
  Proof.
    intros HF Hs Hv. have ? : Sized 𝔄 := Hs.
    have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    iIntros "#LFT #W #InclT £ (%x & %fbs & -> & %Hb & Pt & Res)".
    iDestruct (bkfrz_length with "Pt") as %Hlen.
    iMod (bkfrz_lend _ α with "LFT W Pt") as "[#GPt InhPt]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iNext.
    iDestruct "Res" as (d' g' [Hd Hg]) "Res".
    iIntros (H ?) "#Gα H".
    iMod (ty_share_res with "LFT InclT Gα H Res") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_nmono d'); [lia|].
    iApply (step_fupdN_wand with "Upd"). iIntros ">($ & #Shr & Inh) !>".
    iSplitL.
    - iIntros "#†α".
      iMod ("InhPt" with "†α") as "Pt".
      iMod (fupd_mask_mono with "(Inh †α)") as "Res"; [apply lazyB_Nllft|].
      iExists y, fbs. iSplitR; [done|]. iSplitR; [done|]. iFrame "Pt". destruct m as [|m].
      + iMod (lc_fupd_elim_later with "£ Res") as "Res". iModIntro. iExists d', g'. by iFrame.
      + iModIntro. iNext. iExists d', g'. by iFrame.
    - iExists fbs. iSplit; [iPureIntro; intros π; by rewrite Hb|]. iSplit; [done|].
      rewrite shr_view_sized. iSplit; [iSplit|].
      + iSplit; [by rewrite ty_bsize_eq|]. iExists fbs. iApply (lguards_weaken_later with "GPt"). lia.
      + iApply (ty_shr_depth_mono with "Shr"); lia.
      + iSplit; [by rewrite ty_bsize_eq|]. done.
  Qed.

  (** A resolved unique borrow whose referent is a leaf ([lty_ruleaf]): its pointer cell is lent
      to [α]; what its node keeps of its body ([res_upers]) is the resolved disjunct of the
      resolved ownership of [&uniq{κ} ty], which is shared ([ty_share_res]). The shared value has
      the depths and the index of the body. *)
  Lemma res_bnode_share F α bk {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) child m l' x0 ξi tπ d g tid l :
    lazyE ⊆ F → ptr_valid_range l (syn_bsize (uniq_borₛ 𝔄)) →
    ⊢ llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft (uniq_ty κ ty) -∗
      res_bnodeb bk m κ ty (Some true) child (inr (l', inl (PlaceIn x0), ξi)) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗
            res_bnodeb bk m κ ty (Some true) child (inr (l', inl (PlaceIn x0), ξi)) tπ d g tid l) ∗
          node_xsview α (uniq_ty κ ty) (inr (l', inl (PlaceIn x0), ξi)) tπ d g tid l).
  Proof.
    intros HF Hv. have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    rewrite /res_bnodeb /= ?prfn_pmeta_inl ?prfn_wit_inl.
    iIntros "#LFT #W #Hf ((%bs & %Hbs & Cell) & %Hvv & #Vr & Body)".
    iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iNext.
    iDestruct "Body" as "(#Incl & #Up & Ch)".
    iDestruct "Up" as (d' g' idx Hle) "(#Pt & #Shr & #Obs & #BP)".
    iAssert ((uniq_ty κ ty).(ty_gho_res) (l', x0, ξi, d', g', idx) d g tid)%I as "Res".
    { iFrame "Incl". iSplit; [done|]. iSplit; [iExact "Vr"|]. iSplit; [done|]. iRight. by iFrame "Pt Shr Obs BP". }
    iIntros (H ?) "#Gα H".
    iMod (ty_share_res (uniq_ty κ ty) with "LFT Hf Gα H Res") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & #UShr & _) !>". iSplitL.
    - iIntros "#†α". iMod ("InhC" with "†α") as "Cell".
      iModIntro. iSplitL "Cell". { iExists bs. by iFrame. }
      iSplit; [done|]. iSplit; [iExact "Vr"|]. iApply bi.laterN_intro. iFrame "Incl Ch".
      iExists d', g', idx. by iFrame "Pt Shr Obs BP".
    - iExists (l', x0, ξi, d', g', idx), (inr <$> bs).
      iSplit; [iPureIntro; split_and!; [done|by apply prfn_sval_in|done]|].
      iSplit; [iPureIntro; intros π; by rewrite Hbs|].
      rewrite node_view_sized shr_view_sized. iFrame "UShr".
      iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz (uniq_ty κ ty) l (l', x0, ξi, d', g', idx) (inr <$> bs))%I
        as "#GZ".
      { iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
        rewrite bytes_frz_uniq_bor_gen. iSplitL. { iExists bs. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
      rewrite node_xgrd_sized. iSplit; (iSplit; [by rewrite ty_bsize_eq|]);
        [iExists (inr <$> bs); iApply (lguards_weaken_later with "GZ"); lia|done].
  Qed.

  (** The views of the places of [lty_vcl] that are exactly shareable give their shared views
      ([lty_vcleaf]). *)
  Lemma lty_vcl_vcleaf {𝔄} (lt: lty 𝔄) :
    lty_vcl lt → lty_shrinb false lt → lty_vcleaf 𝔄 lt.
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind'; intros Hv Hs; simpl in Hv; try done.
    - constructor.
    - (* A box. *)
      destruct Hv as [Hz Hv]. destruct Hs as [_ Hs]. constructor; [done|by apply IH].
    - (* A struct. *)
      destruct Hv as [-> Hv]. destruct Hs as (Hnz & Hs). rewrite ltys_shrin_fix in Hs.
      have Hl : ltys_vcleaf 𝔄l lts.
      { clear Hnz. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [constructor|].
        destruct Hv as [Hv1 Hv2], Hs as [Hs1 Hs2].
        constructor; [by apply Hlt|by apply IH']. }
      by constructor.
    - (* A shared-blocked place. *)
      destruct Hs as [Hs _]. by constructor.
    - (* An enum. *)
      destruct Hs as [Hnz Hs]. constructor; [done|by apply IH].
    - (* An unfolded union: its valid fields. *)
      constructor. apply foldr_and_hcmap in Hv. apply foldr_and_hcmap in Hs.
      clear tyl. induction IH as [|𝔅 𝔅l ol lts Hol _ IH']; [constructor|].
      apply HForall_cons_inv in Hv as [Hv1 Hv2]. apply HForall_cons_inv in Hs as [Hs1 Hs2].
      destruct ol as [lt|]; [|constructor; by apply IH'].
      destruct Hv1 as (Hk & Hv1). destruct Hs1 as [_ Hs1].
      constructor; [done|by apply (Hol lt)|by apply IH'].
  Qed.

  (** A shared value of an unfolded union from shared values of its valid entries. *)
  Lemma prfn_sval_union_entries {UL 𝔄l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔄l)
      (ys: plist (λ 𝔅, option (~~𝔅)) 𝔄l) :
    (∀ j, match ys -!! j with
      | Some y => ∃ r, rs -!! j = Some r ∧ prfn_sval r y | None => rs -!! j = None end) →
    prfn_sval (𝔄:=unionₛ UL 𝔄l) (inr (rc, rs)) (rc, ys).
  Proof.
    intros H. apply prfn_sval_union_lookup. split; [done|]. intros j. specialize (H j).
    change (match rs -!! j, ys -!! j with
      | Some r, Some z => prfn_sval r z | None, None => True | _, _ => False end).
    destruct (ys -!! j) as [y|].
    - destruct H as (r & -> & Hy). done.
    - by rewrite H.
  Qed.

  (** The view of a sized exactly shareable place of [lty_vcl] at the refinement of a value
      [y]: [y] is the shared value of the refinement (the enums are at the variant of [y]). *)
  Lemma lty_vcl_view_sval {𝔄} (lt: lty 𝔄) :
    lty_vcl lt → lty_shrin lt → syn_sized 𝔄 → ∀ κ m segs y ζm q d g tid l,
    lty_view lt κ m segs (lty_pat lt) (lty_rfn lt y ζm q) d g tid l -∗
      ⌜prfn_sval (lty_rfn lt y ζm q) y⌝.
  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hv Hs Hz κv m segs y ζm q d g tid l; simpl in Hv; try done.
    - iIntros "_ !%". apply prfn_sval_in_refl.
    - (* A box: its location and bytes, and the shared value of its pointee. *)
      destruct Hv as [Hz' Hv]. destruct Hs as [_ Hs]. destruct y as [[l' bs] y0].
      cbn [lty_view lty_pat lty_rfn pat_own]. rewrite /view_own.
      iIntros "(_ & _ & _ & _ & _ & V)". iDestruct (IH Hv Hs Hz' with "V") as %H. done.
    - (* A struct: the shared values of its fields. *)
      destruct Hv as [-> Hv]. destruct Hs as (Hnz & Hs). rewrite ltys_shrin_fix in Hs.
      rewrite lty_rfn_struct prfn_sval_struct /=. iIntros "[Fs _]".
      iStopProof. generalize (struct_offsets L 𝔄l) as offsets. generalize 0%nat as j.
      revert y Hv Hs Hnz. clear Hz. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH'];
        intros y Hv Hs Hnz j offsets; [by iIntros "_"|].
      destruct y as [y ys]. destruct Hv as [Hv1 Hv2], Hs as [Hs1 Hs2].
      move: Hnz => /andb_True [Hz1 Hz2]. destruct offsets as [|o offsets]; [by iIntros "[]"|].
      rewrite fields_rfn_cons /=. iIntros "[F Fs]".
      iDestruct (Hlt Hv1 Hs1 Hz1 with "F") as %H1.
      iDestruct (IH' ys Hv2 Hs2 Hz2 (S j) offsets with "Fs") as %H2. done.
    - (* A shared-blocked place: a leaf, or the shared value of its shared view, which is the
         value. *)
      destruct Hs as [Hs _]. destruct (lty_ofty_case ltc) as [[ty ->]|Hn].
      { iIntros "_ !%". apply prfn_sval_in_refl. }
      have He : ∀ 𝔅, 𝔄 = sliceₛ 𝔅 → syn_sized 𝔅 by intros ? ->; apply syn_sized_slice in Hz.
      rewrite /= Hn /=. iIntros "V". iDestruct "V" as (y' Hy') "_".
      have Heq := lty_rfn_sval_exact ltc Hs (or_introl Hz) He _ _ _ _ Hy'. by subst y'.
    - (* An enum: at the variant of the value, the shared value of its payload. *)
      destruct Hs as [Hnz Hs]. have Hzi := Hnz.
      cbn [lty_view lty_pat lty_rfn pat_sum].
      destruct (psum_proj i y) as [y0|] eqn:Hy; last first.
      { rewrite /prfn_dummy /view_sum. by iIntros "[]". }
      have -> := psum_proj_Some _ _ _ Hy. rewrite view_sum_prfn_sum. iIntros "[_ V]".
      iDestruct (IH Hv Hs Hzi with "V") as %H. iPureIntro. apply prfn_sval_sum. by exists y0.
    - (* An unfolded union: the shared values of its valid fields. *)
      apply foldr_and_hcmap in Hv. rewrite HForall_hlookup_iff in Hv.
      apply foldr_and_hcmap in Hs. rewrite HForall_hlookup_iff in Hs. rewrite HForall_hlookup_iff in IH.
      destruct y as [rc ys]. rewrite lty_rfn_union. case_decide as Hpx; last first.
      { rewrite /prfn_dummy. cbn [lty_view]. rewrite /view_union. by iIntros "[]". }
      have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (lts +!! j).
      { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
      cbn [lty_view fst snd]. rewrite /view_union. iIntros "(_ & %X & %fbs & %bπu & _ & _ & _ & Vs)".
      iAssert ⌜∀ j: fin (length 𝔄l), match ys -!! j with
        | Some yj => ∃ r, uentries_rfn lts ζm q ys -!! j = Some r ∧ prfn_sval r yj
        | None => uentries_rfn lts ζm q ys -!! j = None end⌝%I with "[Vs]" as %Hj.
      { iIntros (j). have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [k Hk].
        iDestruct (big_sepL_lookup with "Vs") as "V"; [done|].
        rewrite uentries_rfn_lookup hmap_hlookup.
        destruct (ys -!! j) as [yj|] eqn:Hy; last first.
        { iPureIntro. by destruct (lts +!! j). }
        destruct (proj1 (Hsome j) (mk_is_Some _ _ Hy)) as [lt Hlt]. rewrite Hlt.
        cbn [uvchild]. rewrite (_: pat_nth _ j = lty_pat lt); [|by rewrite /pat_nth /= hcmap_lookup Hlt].
        have Hvj := Hv j. have Hsj := Hs j. rewrite Hlt in Hvj Hsj.
        destruct Hvj as (_ & Hvj). destruct Hsj as [Hnz Hsj].
        iDestruct (IH j lt Hlt Hvj Hsj Hnz with "V") as %H.
        iPureIntro. by eexists. }
      iPureIntro. by apply prfn_sval_union_entries.
  Qed.

  (** A resolved unique borrow whose referent is a compound place of [lty_vcl]: its pointer cell
      is lent to [α]; the view of its referent gives the shared view of the referent at its
      value, at [α ⊓ κ] (included in the lifetimes of its shared-blocked parts), and its node
      keeps the observation of the resolution at the denotation of the referent, which is the
      value. The shared value has the depths of the view. *)
  Lemma res_bnode_cpd_share F α bk {𝔄} `{!Sized 𝔄} κ (lt: lty 𝔄) m l' x0 ξi ζm q tπ d g tid l :
    lazyE ⊆ F → lty_vcl lt → lty_shrin lt → ptr_valid_range l (syn_bsize (uniq_borₛ 𝔄)) →
    ⊢ llft_ctx -∗ bk_wf bk -∗ α ⊑ ty_lft (uniq_ty κ (lty_fold lt)) -∗ α ⊑ lty_rlft lt -∗
      res_bnodeb bk m κ (lty_fold lt) (Some false)
        (λ r' d' g' tid l', lty_view lt κ 0 [] (lty_pat lt) r' d' g' tid l')
        (inr (l', lty_rfn lt x0 ζm q, ξi)) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ res_bnodeb bk m κ (lty_fold lt) (Some false)
            (λ r' d' g' tid l', lty_view lt κ 0 [] (lty_pat lt) r' d' g' tid l')
            (inr (l', lty_rfn lt x0 ζm q, ξi)) tπ d g tid l) ∗
          node_xsview α (uniq_ty κ (lty_fold lt)) (inr (l', lty_rfn lt x0 ζm q, ξi)) tπ d g tid l).
  Proof.
    intros HF Hvc Hsh Hv. have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    rename select (Sized 𝔄) into Hz.
    have Hw : prfn_wit (lty_rfn lt x0 ζm q) = x0.
    { apply lty_rfn_wit; [done|by left|]. intros ? ->. by apply syn_sized_slice in Hz. }
    have Hvl := lty_vcl_vcleaf lt Hvc Hsh.
    rewrite /res_bnodeb /= ?/prfn_pmeta ?Hw.
    iIntros "#LFT #W #Hf #Hr ((%bs & %Hbs & Cell) & %Hvv & #Vr & Body)".
    iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iNext.
    iDestruct "Body" as "(#Incl & #Obs & %d' & %g' & %Hle & V)".
    iEval (rewrite /res_upers) in "Obs". rewrite ?Hw.
    iDestruct (lty_vcl_view_sval lt Hvc Hsh Hz with "V") as %Hsv.
    iDestruct (proj1 (vcleaf_view_gen κ) _ lt Hvl 0 [] x0 ζm q d' g' tid l' with "V") as "[V [#NV _]]";
      [exact Hz|by rewrite ty_vvalid_sized ty_bsize_eq in Hvv|].
    rewrite node_view_sized. iDestruct "NV" as "(Pt0 & Shr0)".
    iAssert (α ⊓ κ ⊑ κ ⊓ lty_rlft lt)%I as "#Iβ".
    { iApply llftl_incl_glb; [iApply llftl_intersect_incl_r|].
      iApply (llftl_incl_trans with "[] Hr"). iApply llftl_intersect_incl_l. }
    iApply shr_proc_intro. iSplitL.
    - iIntros "#†α". iMod ("InhC" with "†α") as "Cell".
      iModIntro. iSplitL "Cell". { iExists bs. by iFrame. }
      iSplit; [done|]. iSplit; [iExact "Vr"|]. iApply bi.laterN_intro. iFrame "Incl". iSplitR; [done|].
      iExists d', g'. by iFrame.
    - iExists (l', x0, ξi, d', g', idx_dummy), (inr <$> bs).
      iSplit; [iPureIntro; split_and!; [done|exact Hsv|done]|].
      iSplit; [iPureIntro; intros π; by rewrite Hbs|].
      iAssert (@[α] &&{↑NllftG; 1}&&>
          bytes_frz (&uniq{κ} (lty_fold lt)) l (l', x0, ξi, d', g', idx_dummy) (inr <$> bs))%I
        as "#GZ".
      { iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
        rewrite bytes_frz_uniq_bor_gen. iSplitL. { iExists bs. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
      rewrite node_view_sized node_xgrd_sized shr_view_sized. iSplit; last first.
      { iSplit; [by rewrite ty_bsize_eq|]. done. }
      iSplit.
      { iSplit; [by rewrite ty_bsize_eq|]. iExists (inr <$> bs).
        iApply (lguards_weaken_later with "GZ"); lia. }
      iSplit; [done|]. iSplit; [iExact "Vr"|]. iSplit; [iPureIntro; lia|].
      iSplit; [iApply (vbytes_grd_later_mono with "[]"); [|iApply (vbytes_grd_trans_r with "Iβ Pt0")]; lia|].
      iSplit.
      { iRight. iApply (proph_obs_impl with "Obs")=> π ->. by apply prfn_sval_den. }
      iNext. iApply (ty_shr_depth_mono _ _ d' g'); [lia|lia|]. iApply (ty_shr_lft_mono0 with "Iβ Shr0").
  Qed.

  (** The node is kept, and shared again from its shared view at [β ⊒ α]. *)
  Lemma keep_share F α m d (P: iProp Σ) (V: iProp Σ) :
    P -∗ V ={F}=∗ |={F}▷=>^m shr_proc F α d (([†α] ={lazyB}=∗ P) ∗ V).
  Proof.
    iIntros "P V !>". iApply step_fupdN_intro; [done|]. iNext. iApply shr_proc_intro.
    iFrame "V". by iIntros "_ !>".
  Qed.

  (** The slice place of an array at a byte tree: the slice place of its elements, and its
      padding. *)
  Lemma ltype_bown_asslice_sshape {iv: bool} {𝔄} bk n `{!ArrayLen n} (ty: type 𝔄) (lt: lty (sliceₛ 𝔄)) m
      (y: ~~(arrayₛ n 𝔄)) ζm q tπ d g tid l :
    lty_sshape lt →
    ltype_obownb bk true false false iv (AsSliceLty n ty lt) m (lty_pat (AsSliceLty n ty lt))
      (lty_rfn (AsSliceLty n ty lt) y ζm q) tπ d g tid l ⊣⊢
    ltype_obownb bk true false false iv lt m (lty_pat lt) (lty_rfn lt (array_to_list y) ζm (fcode 0 ++ q))
      tπ d g tid l ∗ struct_pad (array_lay n 𝔄) (replicate n 𝔄) l.
  Proof.
    intros Hs. rewrite /= /asslice_bnode parray_to_list_set;
      [|by rewrite length_lty_rfn_sshape // length_array_to_list].
    by rewrite -(lty_rfn_sshape lt).
  Qed.

  (** The fields of a struct, in parallel. *)
  Lemma fields_shrin_share {iv: bool} F α bk {𝔄l} (lts: hlist lty 𝔄l) :
    lazyE ⊆ F → HForall (λ _ lt, shrin_share_stmt F α lt) lts → ltys_shrinb true lts →
    ∀ m ζm q j ys offsets tπs d g tid l, forallb syn_sized 𝔄l → length offsets = length 𝔄l →
    (∀ k (o: nat) 𝔅, offsets !! k = Some o → 𝔄l !! k = Some 𝔅 →
      ptr_valid_range (l +ₗ o) (syn_bsize 𝔅)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ foldr bi_sep True (hcmap (λ _ lt, lty_cfacts α lt) lts) -∗
      £(hsum (λ _ lt, lty_scnt lt) lts) -∗
      fields_bnode offsets (hmap (lbown bk iv m) lts) (hcmap (λ _ lt, lty_pat lt) lts)
        (fields_rfn ζm q lts j ys) tπs d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ fields_bnode offsets (hmap (lbown bk iv m) lts) (hcmap (λ _ lt, lty_pat lt) lts)
            (fields_rfn ζm q lts j ys) tπs d g tid l) ∗
          ∃ ys' fbss, ⌜fields_sval (fields_rfn ζm q lts j ys) ys'⌝ ∗
            ⌜∀ π, (λ tπ, bt_bytes (tπ π)) <$> tπs = fbss⌝ ∗
            fields_shr_view α (hmap (λ _ lt, lty_fold lt) lts) offsets d g tid l ys' ∗
            fields_frz_xgrd (llft_alive α) (↑NllftG) 1 l offsets (hmap (λ _ lt, lty_fold lt) lts) ys' fbss).
  Proof.
    intros HF IH. have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    induction IH as [|𝔄 𝔄l lt lts Hlt _ IH'];
      intros Hs m ζm q j ys offsets tπs d g tid l Hnz Hlen Hv.
    { iIntros "_ _ _ _ _ _ %Ht". subst tπs. iApply (keep_share with "[]"); [by iPureIntro|].
      by iExists -[], []. }
    destruct Hs as [Hs1 Hs2]. move: Hnz => /andb_True [Hz1 Hz2].
    have Hsz := Hz1. have ? : Sized 𝔄 := Hsz.
    destruct offsets as [|o offsets]; [done|]. simpl in Hlen.
    iIntros "#LFT #PROPH #UNIQ #W [#Hf #Hfs] £". iDestruct (lc_split with "£") as "[£1 £s]".
    destruct tπs as [|tπ tπs]; [by iIntros "[]"|]. iIntros "[C Cs]".
    destruct ys as [y ys].
    iMod (Hlt Hs1 (or_introl Hsz) bk _ m y ζm (fcode j ++ q) tπ d g tid (l +ₗ o)
      with "LFT PROPH UNIQ W Hf £1 C") as "C".
    { intros ? ->. by apply syn_sized_slice in Hsz. }
    { rewrite syn_vbsize_sized //. by apply (Hv 0%nat). }
    iMod (IH' Hs2 m ζm q (S j) ys offsets tπs d g tid l with "LFT PROPH UNIQ W Hfs £s Cs") as "Cs";
      [done|lia|by intros k; apply (Hv (S k))|].
    iModIntro. iCombine "C Cs" as "CCs". iApply (step_fupdN_wand with "CCs").
    iIntros "[C Cs]". iApply (shr_proc_wand with "[C Cs]"); [by iApply (shr_proc_sep with "C Cs")|].
    iIntros "[[I V] [Is Vs]] !>". iSplitL "I Is".
    - iIntros "#†α". iMod ("I" with "†α") as "$". by iMod ("Is" with "†α") as "$".
    - iDestruct "V" as (y' fb Hy' Hfb) "[V Z]". iDestruct "Vs" as (ys' fbss Hys' Hfbss) "[Vs Zs]".
      iExists (y' -:: ys'), (fb :: fbss).
      iSplit; [iPureIntro; rewrite fields_rfn_cons; by split|].
      iSplit; [iPureIntro; intros π; by rewrite fmap_cons Hfb Hfbss|].
      rewrite node_view_sized node_xgrd_sized. iFrame "V Vs Z Zs".
  Qed.

  (** The fields of an array. *)
  Lemma fields_sval_parray {𝔄} n (rs: plist (λ 𝔅, prfn 𝔅) (replicate n 𝔄)) ys :
    fields_sval rs ys ↔ Forall2 (λ r y, prfn_sval r y) (parray_to_list rs) (parray_to_list ys).
  Proof.
    induction n as [|n IH]; [destruct rs, ys; split; [constructor|done]|].
    destruct rs as [r rs], ys as [y ys]. rewrite !parray_to_list_cons Forall2_cons -IH. done.
  Qed.

  Lemma lc_big_sepL2 {A B} n (xs: list A) (ys: list B) :
    length xs = length ys → £(length xs * n) -∗ [∗ list] _;_ ∈ xs;ys, £ n.
  Proof.
    revert ys. induction xs as [|x xs IH]; intros [|y ys] Hl; try done; [by iIntros|].
    rewrite /= lc_split. iIntros "[$ £]". iApply (IH with "£"). simpl in Hl. lia.
  Qed.

  (** A unique borrow whose referent is a leaf ([lty_uleaf]: [OfTy ty], or [ShrBlocked (OfTy
      ty) β] at [β ⊒ α], [shr_blocked_uniq]), shared as [&uniq{κ} ty]: its pointer cell is lent
      to [α]; an unblocked referent (the body of the borrow) is lent to [α] and shared
      ([ty_share] of [&uniq{κ} ty]); a shared-blocked referent is kept, and its shared view and
      a guard of the token of the borrow give the sharing predicate: as for a shared-blocked
      compound referent ([uniq_cpd_share]), the observer of the borrow is unreserved and its
      token lent to [α] with the owner's half of the state. The shared value has the depths and
      the index of the body. *)
  Lemma uniq_leaf_share {iv: bool} F α bk {𝔄} (lt: lty 𝔄) κ m y ζm q tπ d g tid l :
    lazyE ⊆ F → lty_uleaf lt → ptr_valid_range l (syn_bsize (uniq_borₛ 𝔄)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ lty_cfacts α (UniqLty lt κ) -∗
      £(lty_scnt (UniqLty lt κ)) -∗
      ltype_obownb bk true false false iv (UniqLty lt κ) m (lty_pat (UniqLty lt κ))
        (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ ltype_obownb bk true false false iv (UniqLty lt κ) m (lty_pat (UniqLty lt κ))
            (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l) ∗
          node_xsview α (lty_fold (UniqLty lt κ)) (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l).
  Proof.
    intros HF Hl Hv. have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    destruct y as [[[[[l' x0] ξi] dy] gy] idy].
    destruct lt as [ty| | | | |? lt' β| | | | | | | | | | | | |Aa ka Hka tya wa lta|𝔅s ELs ltss| |]; try done.
    - iIntros "#LFT _ _ #W [#Hf _] £ Own". cbn.
      rewrite prfn_pmeta_inl prfn_wit_inl.
      iDestruct "Own" as (tπ') "((%bs & %Hbs & Cell) & %Hvv & #Vu & ⧗ & #TIME & T & Body)".
      iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
      iModIntro. iApply step_fupdN_intro; [done|]. iNext.
      iDestruct "Body" as "(#Incl & %d' & %g' & %Hle & (%x & %idx & %Hx & %Hpm & Body) & %Htr)".
      simpl in Hx. subst x.
      iAssert ((&uniq{κ} ty0).(ty_gho_own) (l', x0, ξi, d', g', idx) d g tid)%I
        with "[Body]" as "Gho".
      { iFrame "Incl Body Vu". iPureIntro. split; [done|lia]. }
      iDestruct (ty_gho_pers_impl with "Gho") as "#Pers".
      iIntros (H ?) "#Gα H".
      iMod (llftl_borrow _ α with "LFT Gho") as "[BorG InhG]"; [done|].
      iMod (ty_share (&uniq{κ} ty0) F α (l', x0, ξi, d', g', idx) d g tid H
        with "LFT Hf Pers Gα H BorG") as "Upd"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ #Shr] !>". iSplitL.
      + iIntros "#†α".
        iMod ("InhC" with "†α") as "Cell".
        iMod (fupd_mask_mono with "(InhG †α)") as "Gho"; [apply lazyB_Nllft|].
        iAssert (|={lazyB}=> ▷^m (&uniq{κ} ty0).(ty_gho_own) (l', x0, ξi, d', g', idx) d g tid)%I
          with "[£ Gho]" as ">Gho".
        { destruct m as [|m]; [by iMod (lc_fupd_elim_later with "£ Gho") as "$"|].
          iModIntro. by iNext. }
        iModIntro. iExists tπ'. iFrame "T ⧗ TIME".
        iSplitL "Cell".
        { iExists bs. by iFrame. }
        iSplit; [done|]. iSplit; [iExact "Vu"|]. iNext. iDestruct "Gho" as "(_ & _ & _ & _ & Body)". iFrame "Incl".
        iExists d', g'. iSplit; [done|]. iSplit; [|done]. iExists x0, idx. by iFrame.
      + iExists (l', x0, ξi, d', g', idx), (inr <$> bs).
        iSplit; [iPureIntro; split_and!; [done|by apply prfn_sval_in|done]|].
        iSplit; [iPureIntro; intros π; by rewrite Hbs|].
        iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz (&uniq{κ} ty0) l (l', x0, ξi, d', g', idx) (inr <$> bs))%I
          as "#GZ".
        { iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
          rewrite bytes_frz_uniq_bor_gen. iSplitL. { iExists bs. by iFrame. }
          iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
        rewrite node_view_sized node_xgrd_sized shr_view_sized. iFrame "Shr".
        iSplit; (iSplit; [by rewrite ty_bsize_eq|]);
          [iExists (inr <$> bs); iApply (lguards_weaken_later with "GZ"); lia|done].
    - destruct lt' as [ty| | | | | | | | | | | | | | | | | |Aa ka Hka tya wa lta|𝔅s ELs ltss| |]; try done.
      iIntros "#LFT #PROPH #UNIQ #W [#Hf #Hfβ] £ Own". cbn.
      rewrite prfn_pmeta_inl prfn_wit_inl.
      iDestruct "Own" as (tπ') "((%bs & %Hbs & Cell) & %Hvv & #Vu & ⧗ & #TIME & T & Body)".
      iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
      iModIntro. iApply step_fupdN_intro; [done|]. iNext.
      iDestruct "Body" as "(#Incl & %d' & %g' & %Hle & Ref & %Htr)".
      rewrite /shr_blocked_uniq. iDestruct "Ref" as "[#[Pt Shr0] C]".
      set r' : prfn _ := inl (PlaceIn x0).
      iDestruct "C" as (x₀ κp γ γf idx ζl)
        "(#Inclp & %Hr & %Hcm & #Mo & Tok & [%tπc [Gh %Hdep0]] & Tf & ⧗b & #Bor)".
      iAssert (α ⊓ κ ⊑ β)%I as "#Iβ".
      { iApply (llftl_incl_trans with "[] Hfβ"). iApply llftl_intersect_incl_l. }
      iIntros (H ?) "#Gα H".
      iAssert (α ⊑ κ)%I as "#Iακ".
      { iApply (llftl_incl_trans with "Hf"). iApply llftl_intersect_incl_l. }
      iAssert (H &&{↑NllftG}&&> @[κ])%I as "#Gκ". { iApply (guards_transitive with "Gα Iακ"). }
      (* The observer, unreserved. *)
      iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gκ H Tok Bor") as "[Tok H]";
        [trans lazyE; [rewrite /lazyE; solve_ndisj|done]|].
      (* Lend the token of the borrow, with the owner's half of the state and its token. *)
      set c := uniq_cell x₀ d' g' γ. set ξ := uniq_prvar x₀ ξi.
      set node := leaf_cnode ty0.
      set st := lstate_t (PatShrBlocked β PatLeaf) r' tπc.
      iMod (llftl_borrow _ α (proph_bor_tok ξ c idx ∗ (ghost_var γ (1/2) st ∗ cpd_tok γf))
        with "LFT [Tok Gh Tf]") as "[BorT InhT]"; [done|by iFrame|].
      iMod (proph_bor_tok_share_gen F κ α ξ c idx
        (cpd_gbody κp γf ty0 (syn_pmeta x₀) node tid l') (ghost_var γ (1/2) st ∗ cpd_tok γf)
        ((ghost_var γ (1/2) st ∗ cpd_tok γf) ∗ (⌜prfn_bok r' tπc⌝ ∗
          pat_ok κp (PatShrBlocked β PatLeaf) ∗ ghost_var γ (1/2) st ∗
          cpd_contents κp ty0 (syn_pmeta x₀) node (PatShrBlocked β PatLeaf) r' tπc d' g' tid l'))
        (λ wπ, ⌜∀ π, bt_bytes (tπc π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝)%I
        with "LFT Bor [] BorT") as "(_ & #TokG & _)";
        [trans lazyE; [rewrite /lazyE; solve_ndisj|done]| |].
      { iIntros "!> !>" (wπ2). iPoseProof (cpd_gbody_pin κp γ γf ty0 (syn_pmeta x₀) node
          (PatShrBlocked β PatLeaf) r' tπc x₀ d' g' tid l') as "#Pin".
        iSplit.
        - iIntros "H". iDestruct ("Pin" $! wπ2 with "H") as "[$ (% & % & % & $ & $ & $)]". done.
        - iIntros "[[% %] [E (% & Ok2 & Gh2 & C2)]]". iDestruct ("Pin" $! wπ2) as "[_ P2]".
          iApply "P2". iSplitL "E"; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
          iFrame. }
      iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro. iFrame "H".
      iSplitL "InhC InhT ⧗ T ⧗b".
      + iIntros "#†α".
        iMod ("InhC" with "†α") as "Cell".
        iMod (fupd_mask_mono with "(InhT †α)") as "(>Tok & >Gh & >Tf)"; [apply lazyB_Nllft|].
        iModIntro. iExists tπ'. iFrame "T ⧗ TIME".
        iSplitL "Cell".
        { iExists bs. by iFrame. }
        iSplit; [done|]. iSplit; [iExact "Vu"|]. iNext. iFrame "Incl". iExists d', g'. iSplit; [done|]. iSplit; [|done].
        rewrite /shr_blocked_uniq. iFrame "Pt Shr0".
        iExists x₀, κp, γ, γf, idx, []. iFrame "Inclp Mo Tf ⧗b Bor".
        iSplit; [iPureIntro; apply prfn_rsv_in|]. iSplit; [done|].
        iSplitL "Tok"; [iRight; by iFrame "Tok"|]. iExists tπc. by iFrame "Gh".
      + iExists (l', x0, ξi, d', g', idx), (inr <$> bs).
        iSplit; [iPureIntro; split_and!; [done|by apply prfn_sval_in|done]|].
        iSplit; [iPureIntro; intros π; by rewrite Hbs|].
        iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz (&uniq{κ} ty0) l (l', x0, ξi, d', g', idx) (inr <$> bs))%I
          as "#GZ".
        { iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
          rewrite bytes_frz_uniq_bor_gen. iSplitL. { iExists bs. by iFrame. }
          iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
        rewrite node_view_sized node_xgrd_sized shr_view_sized. iSplit; last first.
        { iSplit; [by rewrite ty_bsize_eq|]. done. }
        iSplit.
        { iSplit; [by rewrite ty_bsize_eq|]. iExists (inr <$> bs).
          iApply (lguards_weaken_later with "GZ"); lia. }
        iSplit; [done|]. iSplit; [iExact "Vu"|]. iSplit; [iPureIntro; lia|].
        iSplit; [iApply (vbytes_grd_later_mono with "[]"); [|iApply (vbytes_grd_trans_r with "Iβ Pt")]; lia|].
        iSplit.
        { iLeft. rewrite (uniq_prvar_irrel x0 x₀). iApply (lguards_weaken_later with "TokG"). lia. }
        iNext. iApply (ty_shr_depth_mono _ _ d' g'); [lia|lia|]. iApply (ty_shr_lft_mono0 with "Iβ Shr0").
  Qed.

  (** The contents of a compound body at a tree that agrees with the tree of its state. *)
  Lemma cpd_contents_agree {𝔄} κp (ty: type 𝔄) pm node p r tπ tπ' d g tid l :
    bt_agree tπ tπ' →
    cpd_contents κp ty pm node p r tπ' d g tid l -∗ cpd_contents κp ty pm node p r tπ d g tid l.
  Proof.
    iIntros (Hag) "C". iSplit.
    - iDestruct "C" as "[U _]". iApply (guarded_upd_mono with "[] U").
      iIntros "[$ (%t & %Ht & N)] !>". iExists t. iFrame "N". iPureIntro.
      intros π. by rewrite Ht Hag.
    - iDestruct "C" as "[_ L]". iApply (leaf_contents_ext with "L"); intros π; [done|by rewrite Hag].
  Qed.

  (** A unique borrow whose referent is a shared-blocked compound place ([lty_ucpd]: shared in
      the body of the borrow at [β ⊒ α], with no unique borrow inside, unions allowed): the pointer cell is lent
      to [α]; the shared view of the referent is copied out of the body (opened with the guard
      of [κ] and a credit, closed unchanged); the observer of the borrow is unreserved (the
      refinement of the referent is not prophetic) and its token is lent to [α] with the owner's
      half of the state, which gives the guard of the token of the borrow. The inheritance gives
      back the owner with the unreserved observer ([cpd_rtok]). The shared value has the depths
      and the index of the body. *)
  Lemma uniq_cpd_share {iv: bool} F α bk {𝔄} (lt: lty 𝔄) κ m y ζm q tπ d g tid l :
    lazyE ⊆ F → lty_ucpd lt → ptr_valid_range l (syn_bsize (uniq_borₛ 𝔄)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ bk_wf bk -∗ lty_cfacts α (UniqLty lt κ) -∗
      £(lty_scnt (UniqLty lt κ)) -∗
      ltype_obownb bk true false false iv (UniqLty lt κ) m (lty_pat (UniqLty lt κ))
        (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ ltype_obownb bk true false false iv (UniqLty lt κ) m (lty_pat (UniqLty lt κ))
            (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l) ∗
          node_xsview α (lty_fold (UniqLty lt κ)) (lty_rfn (UniqLty lt κ) y ζm q) tπ d g tid l).
  Proof.
    intros HF Hu Hv. have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    have ?: ↑Nllft ∪ ↑prophN ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    destruct y as [[[[[l' x0] ξi] dy] gy] idy].
    destruct lt as [| | | | |𝔅 lt' β| | | | | | | | | | | | |Aa ka Hka tya wa lta|𝔅s ELs ltss| |]; try done.
    destruct Hu as (Hn & Hz & Hc & Huk & Hs & Hq). have ? : Sized 𝔅 := Hz.
    set r' := lty_rfn lt' x0 ζm (false :: q). set ty := lty_fold lt'.
    have Hrsv : prfn_rsv r' [] by apply lty_rfn_ushrin_rsv.
    iIntros "#LFT #PROPH #UNIQ #W [#Hf #Hfβ] £ Own".
    iEval (cbn [ltype_obownb lty_pat lty_rfn pat_uniq]; rewrite /uniq_bnodeb /uown_t /= Hn) in "Own".
    iDestruct "Own" as (tπ') "((%bs & %Hbs & Cell) & %Hvv & #Vu & ⧗ & #TIME & T & Body)".
    iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
    iModIntro. iApply step_fupdN_intro; [done|]. iNext.
    iDestruct "Body" as "(#Incl & %d' & %g' & %Hle & (_ & Ref))".
    iDestruct "Ref" as (x₀ κp γ γf idx ζl) "(#Inclp & %Hr & %Hcm & #Mo & Tok & [Gh %Hdep0] & Tf & ⧗b & #Bor)".
    iIntros (H ?) "#Gα H".
    iAssert (α ⊑ κ)%I as "#Iακ".
    { iApply (llftl_incl_trans with "Hf"). iApply llftl_intersect_incl_l. }
    iAssert (α ⊑ ty_lft ty)%I as "#Iαt".
    { iApply (llftl_incl_trans with "Hf"). iApply llftl_intersect_incl_r. }
    iAssert (H &&{↑NllftG}&&> @[κ])%I as "#Gκ". { iApply (guards_transitive with "Gα Iακ"). }
    iAssert (H &&{↑NllftG}&&> @[ty_lft ty])%I as "#Gty". { iApply (guards_transitive with "Gα Iαt"). }
    (* The observer, unreserved. *)
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Gκ H Tok Bor") as "[Tok H]"; [done|].
    (* Open the body, copy out the shared view of the referent, and close it unchanged. *)
    iEval (rewrite proph_bor_tok_unfold) in "Tok". iDestruct "Tok" as "[Vo It]".
    iDestruct (proph_idx_bor_gen_unfold with "Bor") as "#BorU".
    iMod (fractional.frac_split_guard_in_half with "H Gα") as (γh) "[H1 [H2 [#Ghf #HBack]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Ghκ".
    { iApply (guards_transitive with "Ghf Iακ"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Ghty".
    { iApply (guards_transitive with "Ghf Iαt"). }
    iMod (llftl_bor_idx_acc_guarded with "LFT BorU It Ghκ H1") as "[Body Back]"; [done|].
    iMod (lc_fupd_elim_later with "£ Body") as (x' wπ) "[Pc Body]".
    iDestruct (uniq_agree with "Vo Pc") as %<-.
    iDestruct "Body" as "[Body|[Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iDestruct "Body" as (p1 r1 t1) "(#Ok & %Hb1 & %Hw1 & %Hbok & Gh' & C)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    iDestruct (cpd_contents_guarded with "C") as "U".
    iMod (guarded_upd_run with "Ghty H2 U") as "(H2 & #⧖ & %tπ'' & %Hag & N)"; [done|].
    iEval (cbn [shrblk_bnode]) in "N". iDestruct "N" as "(#Fa & #Z & Inh)".
    iAssert (ltype_obown true false true false (ShrBlocked lt' β) 0 (PatShrBlocked β (lty_pat lt'))
      r' tπ'' d' g' tid l') with "[Inh]" as "N".
    { rewrite /= Hn. by iFrame "Fa Z Inh". }
    iDestruct "Fa" as "(_ & _ & _ & #Ob)".
    iDestruct (cpd_contents_eager_fat (ShrBlocked lt' β) x₀ κp (PatShrBlocked β (lty_pat lt')) r'
      tπ'' d' g' tid l' with "LFT PROPH UNIQ Ok ⧖ Ob N") as "C"; [done|right; split; [|done]|].
    { have Hsh : lty_ushapeb lt' = false.
      { apply not_true_iff_false=> Hsh. by eapply lty_ushapeb_sized. }
      cbn. by rewrite Hsh. }
    iDestruct (cpd_contents_agree _ _ _ _ _ _ tπ' with "C") as "C"; [done|].
    iEval (cbn [ltype_obownb]; rewrite Hn /=) in "C".
    iMod (fupd_mask_mono (↑Nllft) F (idx_bor_tok idx ∗ fractional.half γh)%I with "[Back Pc Gh' C]") as "[It H1]"; [done| |].
    { iApply "Back". iNext. iExists _, wπ. iFrame "Pc". iLeft. rewrite cpd_body_cell.
      iExists _, _, tπ'. iFrame "Ok Gh' C". done. }
    iMod (fupd_mask_mono with "(HBack H1 H2)") as "H"; [solve_ndisj|].
    (* Lend the token of the borrow, with the owner's half of the state and its token. *)
    set c := uniq_cell x₀ d' g' γ. set ξ := uniq_prvar x₀ ξi.
    set node := (λ p : lpat, shrblk_bnode (lty_ushapeb lt') ty (ltype_obown true false false false lt' 0) p).
    set st := lstate_t (PatShrBlocked β (lty_pat lt')) r' tπ'.
    iMod (llftl_borrow _ α (proph_bor_tok ξ c idx ∗ (ghost_var γ (1/2) st ∗ cpd_tok γf))
      with "LFT [Vo It Gh Tf]") as "[BorT InhT]"; [done|iNext; rewrite proph_bor_tok_unfold; iFrame|].
    iMod (proph_bor_tok_share_gen F κ α ξ c idx
      (cpd_gbody κp γf ty (syn_pmeta x₀) node tid l') (ghost_var γ (1/2) st ∗ cpd_tok γf)
      ((ghost_var γ (1/2) st ∗ cpd_tok γf) ∗ (⌜prfn_bok r' tπ'⌝ ∗
        pat_ok κp (PatShrBlocked β (lty_pat lt')) ∗ ghost_var γ (1/2) st ∗
        cpd_contents κp ty (syn_pmeta x₀) node (PatShrBlocked β (lty_pat lt')) r' tπ' d' g' tid l'))
      (λ wπ, ⌜∀ π, bt_bytes (tπ' π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r' π⌝)%I
      with "LFT Bor [] BorT") as "(_ & #TokG & _)"; [done| |].
    { iIntros "!> !>" (wπ2). iPoseProof (cpd_gbody_pin κp γ γf ty (syn_pmeta x₀) node
        (PatShrBlocked β (lty_pat lt')) r' tπ' x₀ d' g' tid l') as "#Pin".
      iSplit.
      - iIntros "H". iDestruct ("Pin" $! wπ2 with "H") as "[$ (% & % & % & $ & $ & $)]". done.
      - iIntros "[[% %] [E (% & Ok2 & Gh2 & C2)]]". iDestruct ("Pin" $! wπ2) as "[_ P2]".
        iApply "P2". iSplitL "E"; [done|]. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
        iFrame. }
    iAssert (α ⊓ κ ⊑ β)%I as "#Iβ".
    { iApply (llftl_incl_trans with "[] Hfβ"). iApply llftl_intersect_incl_l. }
    iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro. iModIntro. iFrame "H".
    iSplitL "InhC InhT ⧗ T ⧗b".
    - iIntros "#†α".
      iMod ("InhC" with "†α") as "Cell".
      iMod (fupd_mask_mono with "(InhT †α)") as "(>Tok & >Gh & >Tf)"; [apply lazyB_Nllft|].
      iModIntro.
      iEval (cbn [ltype_obownb lty_pat lty_rfn pat_uniq]; rewrite /uniq_bnodeb /uown_t /= Hn).
      iExists tπ'. iFrame "⧗ TIME T".
      iSplitL "Cell"; [iExists bs; by iFrame|].
      iSplit; [done|]. iSplit; [iExact "Vu"|]. iNext. iFrame "Incl". iExists d', g'. iSplit; [done|]. iSplit; [done|].
      iExists x₀, κp, γ, γf, idx, []. iFrame "Inclp Mo Tf ⧗b Bor Gh".
      iSplit; [done|]. iSplit; [done|]. iSplit; [iRight; by iFrame "Tok"|]. done.
    - iDestruct "Z" as (y0 fbs0 Hy0 _) "[[Pt0 Shr0] _]".
      iExists (l', y0, ξi, d', g', idx), (inr <$> bs).
      iSplit; [iPureIntro; split_and!; [done|exact Hy0|done]|].
      iSplit; [iPureIntro; intros π; by rewrite Hbs|].
      iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz (&uniq{κ} ty) l (l', y0, ξi, d', g', idx) (inr <$> bs))%I
        as "#GZ".
      { iEval (rewrite (prfn_pmeta_syn_sized r' y0 Hz)) in "GC".
        iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
        rewrite bytes_frz_uniq_bor_gen. iSplitL. { iExists bs. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
      rewrite node_view_sized node_xgrd_sized shr_view_sized. iSplit; last first.
      { iSplit; [by rewrite ty_bsize_eq|]. done. }
      iSplit.
      { iSplit; [by rewrite ty_bsize_eq|]. iExists (inr <$> bs).
        iApply (lguards_weaken_later with "GZ"); lia. }
      iSplit; [iPureIntro; rewrite ty_vvalid_sized; by rewrite ty_vvalid_sized in Hvv|].
      iSplit; [iApply (vptr_ok_pmeta_wand with "Vu"); by rewrite !(syn_pmeta_sized _ Hz)|].
      iSplit; [iPureIntro; lia|].
      iSplit; [iApply (vbytes_grd_later_mono with "[]"); [|iApply (vbytes_grd_trans_r with "Iβ Pt0")]; lia|].
      iSplit.
      { iLeft. rewrite (uniq_prvar_irrel y0 x₀). iApply (lguards_weaken_later with "TokG"). lia. }
      iNext. iApply (ty_shr_depth_mono _ _ d' g'); [lia|lia|]. iApply (ty_shr_lft_mono0 with "Iβ Shr0").
  Qed.

  (** ** Unfolded unions *)

  (** The chunks of an unfolded union whose valid entries have shared values: no mask
      overlays them. *)
  Lemma prfn_uchunks_sval {UL 𝔅l} rc (rs: plist (λ 𝔅, option (prfn 𝔅)) 𝔅l) π :
    (∀ j r, rs -!! j = Some r → ∃ y, prfn_sval r y) → prfn_uchunks (UL:=UL) rc rs π = rc.
  Proof.
    intros Hs. rewrite /prfn_uchunks. apply (popt_fold_offset_fin_ind' (λ acc, acc = rc)); [done|].
    intros j a b' Ha ->. destruct (Hs j a Ha) as [y Hy]. rewrite (prfn_sval_bmask _ y) //.
    apply uover_none.
  Qed.

  (** The credits of the fields of a union, one share per field. *)
  Lemma lc_ultys {𝔄l} (lts: hlist (λ 𝔄, option (lty 𝔄)) 𝔄l) :
    £(hsum (λ _ ol, match ol with Some lt => lty_scnt lt | None => 0 end) lts) ⊢
      [∗ list] j ∈ fin_enum (length 𝔄l), £(match lts +!! j with Some lt => lty_scnt lt | None => 0 end).
  Proof.
    induction lts as [|𝔄 𝔄l ol lts IH]; [by iIntros|].
    cbn [length fin_enum hsum]. rewrite big_sepL_cons big_sepL_fmap lc_split. iIntros "[$ £]".
    by iApply IH.
  Qed.

  Lemma shrin_share F α : lazyE ⊆ F → ∀ 𝔄 (lt: lty 𝔄), shrin_share_stmt F α lt.
  Proof.
    intros HF. have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    intros 𝔄 lt. rewrite /shrin_share_stmt.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc β IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH|𝔄 ty|𝔄 lt κ IH| |𝔄 lte _|𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl lts IH|
      𝔄 lto tyo κo κlo IHo| |Aa ka Hka tya wa lta IHa|𝔄s ELs ltss IHs|𝔄 φM tyM IHMo IHMm|𝔄 ltS pxS ltX IHS IHX] using lty_ind';
      intros Hs Hz bk iv m y ζm q tπ d g tid l He Hv; simpl in Hs; try done.
    - (* An unblocked leaf. *)
      destruct Hz as [Hz|[]]. have ? : Sized _ := Hz. rewrite syn_vbsize_sized // in Hv.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own". iMod (leaf_bown_share with "LFT W Hf £ Own") as "Upd"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
      iApply (shr_proc_wand with "Upd"). iIntros "[$ (%fbs & %Hfb & _ & V & Z)] !>". iExists y, fbs.
      iSplit; [iPureIntro; by apply prfn_sval_in|]. iSplit; [done|].
      rewrite node_view_sized node_xgrd_sized. by iFrame.
    - (* A unique borrow with a leaf referent, or with a shared-blocked compound referent. *)
      destruct Hz as [Hz|[]]. have ? : Sized _ := Hz.
      rewrite syn_vbsize_sized // in Hv. iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own".
      destruct Hs as [_ [Hl|Hl]].
      + by iApply (uniq_leaf_share with "LFT PROPH UNIQ W Hf £ Own").
      + by iApply (uniq_cpd_share with "LFT PROPH UNIQ W Hf £ Own").
    - (* A box: its pointer cell is lent to [α] and its pointee (sized, or a slice place) is
         shared (in one more step, for the later of the pointee); the shared value has the
         location and the bytes of the refinement (the sharing predicate of [own_ty] and the
         frozen bytes of a box do not depend on the bytes). The shared view of a slice pointee
         is aligned by the facts of the box ([oroot_ok], [node_view_box_pointee]). *)
      destruct Hs as (Hzp & Hs). destruct Hz as [Hz|[]]. have ? : Sized _ := Hz.
      rewrite syn_vbsize_sized // in Hv.
      have Hep := lty_box_shrin_esized lt Hzp. have Hzs := lty_box_shrin_ssized lt Hzp.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own". iDestruct (lc_split 1 with "£") as "[_ £]".
      destruct y as [[l' bs0] y0]. set r' := lty_rfn lt y0 ζm (false :: q).
      have Hpm0 : prfn_pmeta r' = syn_pmeta y0 by apply lty_box_rfn_pmeta.
      iEval (cbn [ltype_obownb lty_pat lty_rfn pat_own]; rewrite /own_bnodeb) in "Own".
      iDestruct "Own" as (tπ') "((%bs & %Htr & Cell) & %Hok & #Vp & %Hd & Fr & %Hpin & %Hpin2 & Own)".
      iEval (rewrite (ltype_bown_vsized true lt) //) in "Own".
      iMod (ptr_vcell_lend _ α with "LFT W Cell") as "[#GC InhC]"; [done|].
      destruct d as [|d']; [done|].
      iMod (IH Hs Hzs [] false (m + 1) y0 ζm (false :: q) tπ' d' g tid l' Hep with "LFT PROPH UNIQ [//] Hf £ Own")
        as "Upd".
      { destruct Hok as [Hok _]. by rewrite -(syn_vbsize_pmeta (prfn_wit r') y0 Hpm0). }
      rewrite step_fupdN_add. iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
      iIntros (H ?) "#Gα H". iModIntro. simpl. iMod "Upd". iModIntro. iNext. iMod "Upd" as "P".
      iMod ("P" with "[//] Gα H") as "P". iModIntro. iApply (step_fupdN_wand with "P").
      iIntros ">[$ [Inh (%y' & %fb' & %Hy' & _ & #V & _)]]".
      have Hpm' : syn_pmeta y' = prfn_pmeta r'.
      { rewrite Hpm0. by eapply lty_rfn_sval_pmeta. }
      iDestruct (node_view_box_pointee lt α y' d' g tid l' (prfn_wit r') Hzp Hok Hpm' with "V")
        as "#V'".
      iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz (own_ty n (lty_fold lt)) l ((l', bs0), y') (inr <$> bs))%I
        as "#GB".
      { iApply (guards_weaken_rhs_wand with "GC"). iIntros "!> C".
        rewrite bytes_frz_box_gen /= Hpm'. iSplitL. { iExists bs. by iFrame. }
        iIntros "(%bs' & %Heq & C)". apply (inj (fmap inr)) in Heq as ->. done. }
      iModIntro. iSplitL.
      + iIntros "#†α". iMod ("InhC" with "†α") as "Cell".
        iMod ("Inh" with "†α") as "Own". iModIntro.
        cbn [ltype_obownb lty_pat lty_rfn pat_own]. rewrite /own_bnodeb. iExists tπ'.
        iFrame "Fr". iSplitL "Cell"; [iExists bs; by iFrame|]. iSplit; [done|]. iSplit; [iExact "Vp"|].
        iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. by rewrite (ltype_bown_vsized true lt).
      + iExists ((l', bs0), y'), (inr <$> bs). iSplit; [iPureIntro; by apply prfn_sval_box|].
        iSplit; [iPureIntro; intros π; by rewrite Htr|].
        rewrite node_view_sized node_xgrd_sized shr_view_sized.
        iDestruct "V'" as "(Pt & Shr)".
        iDestruct (vbytes_grd_valid with "Pt") as %Hvv.
        iSplit; [iSplit|].
        * rewrite ?vbytes_grd_sized. iSplit; [by rewrite ty_bsize_eq|]. iExists (inr <$> bs).
          iApply (lguards_weaken_later with "GB"). lia.
        * iSplit; [done|]. iSplit; [iApply (vptr_ok_pmeta_wand with "Vp"); exact (eq_sym Hpm')|].
          iNext. by iFrame "Pt Shr".
        * iSplit; [by rewrite ty_bsize_eq|]. done.
    - (* A struct (sized: without a tail): its fields in parallel, and its padding. *)
      rewrite ltys_shrin_fix in Hs. destruct Hs as (Hnz & Hs).
      destruct Hz as [Hz|[]]. destruct u; [exfalso; by apply (ltys_tshrin_unsized L lts Hnz)|].
      have ? : Sized _ := Hz.
      iIntros "#LFT #PROPH #UNIQ #W #Hfs £ Own". iDestruct (lc_split 1 with "£") as "[_ £]".
      rewrite lty_rfn_struct /=. iDestruct "Own" as (tπs bs Htπ) "[Fs Pd]".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk true false false iv lt m)).
      have Hb := struct_fields_bounds L 𝔄l.
      rewrite syn_vbsize_sized // in Hv.
      iMod (fields_shrin_share with "LFT PROPH UNIQ W Hfs £ Fs") as "Fs"; [done|done|done|done|
        apply length_struct_offsets| |].
      { intros k o 𝔅 Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hv).
        have Hf : struct_fields L 𝔄l !! k = Some (o, syn_mty 𝔅).
        { by rewrite /struct_fields lookup_zip_with Ho list_lookup_fmap H𝔅. }
        exact (Forall_lookup_1 _ _ _ _ Hb Hf). }
      iMod (llftl_borrow _ α (struct_vpad_atb bk L false 𝔄l
        (prfn_pmeta (𝔄:=structₛ L 𝔄l) (inr (fields_rfn ζm q lts 0 y))) l bs) with "LFT [Pd]")
        as "[Bor Inh]"; [done|by iFrame|].
      iMod (llftl_bor_guard with "LFT Bor") as "#GP0"; [done|].
      iDestruct (struct_vpad_atb_grd with "W GP0") as "#GP"; [solve_ndisj|].
      iModIntro. iApply (step_fupdN_wand with "Fs"). iIntros "Fs".
      iApply (shr_proc_wand with "Fs"). iIntros "[I #V] !>". iSplitL.
      + iIntros "#†α". iMod ("I" with "†α") as "Fs".
        iMod (fupd_mask_mono with "(Inh †α)") as ">Pd"; [apply lazyB_Nllft|].
        iModIntro. iExists tπs, bs. by iFrame "Fs Pd".
      + iDestruct "V" as (ys' fbss Hys' Hfbss) "[V Z]".
        iExists ys', (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)).
        iSplit; [iPureIntro; by apply prfn_sval_struct|].
        iSplit; [iPureIntro; intros π; by rewrite Htπ /struct_tree /= -(Hfbss π) -list_fmap_compose|].
        rewrite (prfn_pmeta_syn_sized (𝔄:=structₛ L 𝔄l) _ ys' Hz).
        rewrite node_view_sized node_xgrd_sized shr_view_struct //.
        rewrite syn_bsize_struct in Hv. iSplit.
        * iFrame "V". iSplit; [done|]. iExists bs. iApply (lguards_weaken_later with "GP"). lia.
        * by iApply (bytes_xgrd_struct_r with "Z [//] GP").
    - (* A shared-blocked place: kept, shared again from its shared view at [β ⊒ α]. *)
      destruct Hs as [Hs Hsn]. destruct Hz as [Hz|[]]. have ? : Sized _ := Hz.
      iIntros "_ _ _ _ #Inclα _ Own". destruct (lty_ofty_case ltc) as [[ty ->]|Hn].
      + iDestruct "Own" as (bπ Ht x fbs ->) "(%Hbπ & #Hpb & #GPt & #Shr & Inh)".
        iApply (keep_share with "[Inh]").
        { iExists bπ. iSplit; [done|]. iExists y, fbs. by iFrame "GPt Shr Inh Hpb". }
        iExists y, fbs. iSplit; [iPureIntro; by apply prfn_sval_in|].
        iSplit; [iPureIntro; intros π; by rewrite Ht Hbπ|].
        rewrite node_view_sized node_xgrd_sized. iSplit.
        * iApply (shr_view_lft_mono with "Inclα"). rewrite shr_view_sized. iFrame "Shr".
          iApply (bytes_xgrd_grd_mono with "GPt"). lia.
        * by iApply (bytes_xgrd_trans_r with "Inclα").
      + iEval (cbn [ltype_obownb lty_pat]; rewrite Hn /=) in "Own".
        iDestruct "Own" as "(#Fa & #V & Inh)".
        iApply (keep_share with "[Inh]"); [rewrite /= Hn /=; by iFrame "Fa V Inh"|].
        iDestruct "V" as (y' fbs Hy' Hfb) "[V' Z']". iExists y', fbs. iSplit; [done|].
        iSplit; [iPureIntro; by apply Hfb|].
        rewrite node_view_sized node_xgrd_sized -vbytes_xgrd_sized. iSplit.
        * by iApply (shr_view_lft_mono with "Inclα").
        * by iApply (vbytes_xgrd_trans_r with "Inclα").
    - (* An enum at a variant: its payload, and the rest of its bytes, lent to [α]. *)
      destruct Hs as [Hnz Hs]. destruct Hz as [Hz|[]]. have ? : Sized _ := Hz.
      have Hzi := Hnz. have ? : Sized (𝔄l !!ₗ i) := Hzi.
      rewrite syn_vbsize_sized // in Hv.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own". iDestruct (lc_split 1 with "£") as "[_ £]".
      cbn [lty_rfn]. destruct (psum_proj i y) as [y0|] eqn:Hy; last first.
      { rewrite /prfn_dummy. by iDestruct "Own" as "[]". }
      have Hy' := psum_proj_Some _ _ _ Hy. subst y.
      iEval (cbn [ltype_obownb lty_pat]; rewrite /sum_bnodeb /prfn_sum psum_proj_pinj) in "Own".
      iDestruct "Own" as (b1 b2 tπ' Htπ) "[Rest Own]".
      iAssert ⌜enum_rest_ok EL 𝔄l i b1 b2⌝%I as %Hrok.
      { destruct bk; iDestruct "Rest" as "(_ & _ & % & _)"; done. }
      iMod (IH Hs (or_introl Hzi) bk true m y0 ζm (false :: q) tπ' d g tid (l +ₗ enum_offset EL 𝔄l i)
        with "LFT PROPH UNIQ W Hf £ Own") as "Own".
      { intros ? Heq. rewrite Heq in Hzi. by apply syn_sized_slice in Hzi. }
      { rewrite syn_vbsize_sized //. apply (ptr_valid_range_shift _ _ _ _ Hv).
        rewrite syn_bsize_enum. apply enum_offset_bound. }
      iMod (llftl_borrow _ α (enum_rest_atb bk EL 𝔄l i l b1 b2) with "LFT [Rest]")
        as "[Bor Inh]"; [done|by iFrame|].
      iMod (llftl_bor_guard with "LFT Bor") as "#GR0"; [done|].
      iDestruct (enum_rest_atb_grd with "W GR0") as "#GR"; [solve_ndisj|by destruct Hrok|].
      iModIntro. iApply (step_fupdN_wand with "Own"). iIntros "Own".
      iApply (shr_proc_wand with "Own"). iIntros "[I #V] !>". iSplitL.
      + iIntros "#†α". iMod ("I" with "†α") as "Own".
        iMod (fupd_mask_mono with "(Inh †α)") as ">Rest"; [apply lazyB_Nllft|].
        iModIntro. iEval (cbn [ltype_obownb lty_pat]; rewrite /sum_bnodeb /prfn_sum psum_proj_pinj).
        iExists b1, b2, tπ'. by iFrame.
      + iDestruct "V" as (y' fb Hy' Hfb) "[V Z]". iExists (pinj i y'), ((inr <$> b1) ++ fb ++ (inr <$> b2)).
        iSplit; [iPureIntro; apply prfn_sval_sum; by exists y'|].
        iSplit; [iPureIntro; intros π; by rewrite Htπ /= Hfb|].
        rewrite !node_view_sized !node_xgrd_sized. iSplit.
        * iApply (shr_view_sum with "[] V"); [done|done|].
          iExists b1, b2. iApply (lguards_weaken_later with "GR"). lia.
        * iApply (bytes_xgrd_sum_r with "GR Z"). by rewrite ty_bsize_eq.
    - (* A shared reference: as an unblocked leaf of its folded type. *)
      destruct Hz as [Hz|[]]. have ? : Sized _ := Hz. rewrite syn_vbsize_sized // in Hv.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ [Own %Hvin]".
      iMod (leaf_bown_share with "LFT W Hf £ Own") as "Upd"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
      iApply (shr_proc_wand with "Upd"). iIntros "[I (%fbs & %Hfb & _ & V & Z)] !>". iSplitL "I".
      + iIntros "#†α". iMod ("I" with "†α") as "$". done.
      + iExists y, fbs. iSplit; [iPureIntro; by apply prfn_sval_in|]. iSplit; [done|].
        rewrite node_view_sized node_xgrd_sized. by iFrame.
    - (* A resolved leaf. *)
      destruct Hz as [Hz|[]]. have ? : Sized _ := Hz. rewrite syn_vbsize_sized // in Hv.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own".
      iMod (res_bleaf_share with "LFT W Hf £ Own") as "Upd"; [done..|].
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
      iApply (shr_proc_wand with "Upd"). iIntros "[$ (%fbs & %Hfb & _ & V & Z)] !>". iExists y, fbs.
      iSplit; [iPureIntro; by apply prfn_sval_in|]. iSplit; [done|].
      rewrite node_view_sized node_xgrd_sized. by iFrame.
    - (* A resolved unique borrow with a leaf referent, or a compound referent of [lty_vcl]. *)
      destruct Hs as (_ & Hzr & [Hl|(Hc & Hvc & Hsh)]); destruct Hz as [Hz|[]]; have ? : Sized _ := Hz;
        have ? : Sized 𝔄 := Hzr; rewrite syn_vbsize_sized // in Hv.
      + iIntros "#LFT #PROPH #UNIQ #W [#Hf _] _ Own". destruct y as [[[[[l' x0] ξi] dy] gy] idy].
        destruct lt; simpl in Hl; try done; try (by destruct (lty_ofty _));
          cbn [ltype_obownb lty_rfn lty_fold lty_ruleaf lty_pat uniq_bor_thin_ptr uniq_bor_current uniq_bor_ξi].
        * by iApply (res_bnode_share with "LFT W Hf Own").
        * by iApply (res_bnode_share with "LFT W Hf Own").
      + iIntros "#LFT #PROPH #UNIQ #W [#Hf #Hr] _ Own". destruct y as [[[[[l' x0] ξi] dy] gy] idy].
        iEval (rewrite (lty_ruleaf_cpd lt Hc)) in "Hr".
        cbn [ltype_obownb lty_rfn lty_fold lty_pat uniq_bor_thin_ptr uniq_bor_current uniq_bor_ξi pat_uniq].
        rewrite (lty_ruleaf_cpd lt Hc).
        by iApply (res_bnode_cpd_share with "LFT W Hf Hr Own").
    - (* A slice of folded elements: each is shared, in parallel; one credit pays for the
         later of all their inheritances. *)
      destruct (lty_ofty_case lte) as [[ty ->]|Hn]; [|by rewrite Hn in Hs].
      have Hz' := He 𝔄 eq_refl. have Hsz : Sized 𝔄 by done.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own".
      iEval (rewrite lty_rfn_slice_ofty; cbn [ltype_obownb lty_pat]; rewrite /slice_bnode) in "Own".
      iDestruct "Own" as (tπs Htπ) "Own". iEval (rewrite /elems_bnode big_sepL2_fmap_l) in "Own".
      iDestruct (big_sepL2_length with "Own") as %Hl.
      iMod (big_sepL2_shr_proc _ α m d _ (λ j x tπ',
        ([†α] ={lazyB}=∗ ▷ bleaf (leaf_bownb bk false m ty PatLeaf) (inl (PlaceIn x)) tπ' d g tid
          (l +ₗ (j * syn_bsize 𝔄)%nat)) ∗
        ⌜(∀ π, bt_bytes (tπ' π) = bt_bytes (tπ' inhabitant)) ∧
          length (bt_bytes (tπ' inhabitant)) = syn_bsize 𝔄⌝ ∗
        shr_view α ty x d g tid (l +ₗ (j * syn_bsize 𝔄)%nat) ∗
        bytes_xgrd (llft_alive α) (↑NllftG) 1 ty (l +ₗ (j * syn_bsize 𝔄)%nat) x
          (bt_bytes (tπ' inhabitant)))%I with "[] Own")
        as "Own"; [done| |].
      { iApply big_sepL2_intro; [done|]. iIntros "!>" (j x tπ' Hj _) "Own".
        iMod (leaf_bown_share_l with "LFT W Hf Own") as "Upd"; [done|done| |].
        { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite /= in Hv |- *.
          have Hlt := lookup_lt_Some _ _ _ Hj.
          etrans; [|exact (Nat.mul_le_mono_r _ _ (syn_bsize 𝔄) Hlt)]. rewrite Nat.mul_succ_l. lia. }
        iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
        iApply (shr_proc_wand with "Upd"). iIntros "[$ (%fb & %Hfb & %Hlen & $ & Z)] !>".
        rewrite (Hfb inhabitant). iFrame "Z". iPureIntro. split; [intros π; by rewrite Hfb|done]. }
      iModIntro. iApply (step_fupdN_wand with "Own"). iIntros "Own".
      iApply (shr_proc_wand with "Own"). iIntros "Own !>". rewrite big_sepL2_sep big_sepL2_sep big_sepL2_sep.
      iDestruct "Own" as "[I [Hp [#V #Z]]]". iDestruct (big_sepL2_pure_1 with "Hp") as %Hfs.
      iSplitL "I £".
      + iIntros "#†α".
        iAssert ([∗ list] j ↦ x; tπ' ∈ y; tπs, |={lazyB}=> ▷ bleaf (leaf_bownb bk false m ty PatLeaf)
          (inl (PlaceIn x)) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I with "[I]" as "I".
        { iApply (big_sepL2_impl with "I"). iIntros "!>" (j x tπ' _ _) "I". by iApply "I". }
        iMod (big_sepL2_fupd with "I") as "I". iDestruct (big_sepL2_later_2 with "I") as "I".
        iMod (lc_fupd_elim_later with "£ I") as "I". iModIntro.
        rewrite lty_rfn_slice_ofty. cbn [ltype_obownb lty_pat]. rewrite /slice_bnode. iExists tπs. iSplit; [done|].
        by rewrite /elems_bnode big_sepL2_fmap_l.
      + iExists y, (concat ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs)). iSplit.
        { iPureIntro. rewrite lty_rfn_slice_ofty. apply Forall2_fmap_l, Forall_Forall2_diag, Forall_forall.
          intros. by apply prfn_sval_in. }
        iSplit; [iPureIntro; intros π; rewrite Htπ; by apply (elems_tree_bytes_const y tπs (syn_bsize 𝔄))|].
        iSplit.
        { iIntros "!>" (ty' Hty _). iEval (rewrite big_sepL2_const_sepL_l) in "V".
          iDestruct "V" as "[_ V']". iApply (big_sepL_impl with "V'"). iIntros "!>" (j x _) "Vy".
          by iApply (shr_view_slice_ty_eq with "Vy"). }
        iExists ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs).
        iSplit; [iPureIntro; split; [done|by apply (elems_tree_bytes_len y tπs)]|].
        iIntros "!>" (ty' Hty _). rewrite big_sepL2_fmap_r. iApply (big_sepL2_impl with "Z").
        iIntros "!>" (j x tπ' _ _) "Zy". by rewrite (bytes_xgrd_same _ _ _ _ ty').
    - (* An array of elements: each is shared, in parallel. *)
      have Hz' := He 𝔄 eq_refl. have Hsz : Sized 𝔄 by done.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own".
      iEval (cbn [ltype_obownb]; rewrite (array_bnode_rfn n lt (λ p, ltype_obownb bk true false false iv lt m p) y ζm q tπ d g tid l)) in "Own".
      iDestruct "Own" as (Hn tπs Htπ) "Own". subst n.
      iDestruct (big_sepL2_length with "Own") as %Hl.
      iDestruct (lc_big_sepL2 (lty_scnt lt) y tπs Hl with "£") as "£s".
      iCombine "£s Own" as "Own". rewrite -big_sepL2_sep.
      have He' : ∀ ℭ, 𝔄 = sliceₛ ℭ → syn_sized ℭ by intros ? ->; apply syn_sized_slice in Hsz.
      iMod (big_sepL2_shr_proc _ α m d _ (λ j x tπ',
        ([†α] ={lazyB}=∗ ltype_obownb bk true false false iv lt m (lty_pat lt)
          (lty_rfn lt x ζm (fcode j ++ q)) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat)) ∗
          ⌜prfn_sval (lty_rfn lt x ζm (fcode j ++ q)) x⌝ ∗
          ⌜(∀ π, bt_bytes (tπ' π) = bt_bytes (tπ' inhabitant)) ∧
            length (bt_bytes (tπ' inhabitant)) = syn_bsize 𝔄⌝ ∗
          node_view α (lty_fold lt) x d g tid (l +ₗ (j * syn_bsize 𝔄)%nat) ∗
          node_xgrd α (lty_fold lt) x (l +ₗ (j * syn_bsize 𝔄)%nat) (bt_bytes (tπ' inhabitant)))%I
        with "[] Own") as "Own"; [done| |].
      { iApply big_sepL2_intro; [done|]. iIntros "!>" (j x tπ' Hj _) "[£ Own]".
        have Hvj : ptr_valid_range (l +ₗ (j * syn_bsize 𝔄)%nat) (syn_bsize 𝔄).
        { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite /= in Hv |- *.
          have Hlt := lookup_lt_Some _ _ _ Hj.
          etrans; [|exact (Nat.mul_le_mono_r _ _ (syn_bsize 𝔄) Hlt)]. rewrite Nat.mul_succ_l. lia. }
        iDestruct (ltype_bown_len with "Own") as %Hlen.
        { by rewrite (lty_rfn_wit lt Hs (or_introl Hsz) He') syn_vbsize_sized. }
        rewrite (lty_rfn_wit lt Hs (or_introl Hsz) He') syn_vbsize_sized // in Hlen.
        iMod (IH with "LFT PROPH UNIQ W Hf £ Own") as "Upd"; [by apply lty_shrin_ushrin|by left|done| |].
        { by rewrite syn_vbsize_sized. }
        iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
        iApply (shr_proc_wand with "Upd"). iIntros "[$ (%y' & %fb & %Hy' & %Hfb & V & Z)] !>".
        have ? := lty_rfn_sval_exact lt Hs (or_introl Hsz) He' _ _ _ _ Hy'. subst y'.
        rewrite (Hfb inhabitant). iFrame "V Z". iPureIntro. split; [done|].
        split; [intros π; by rewrite Hfb|rewrite -(Hfb inhabitant); apply Hlen]. }
      iModIntro. iApply (step_fupdN_wand with "Own"). iIntros "Own".
      iApply (shr_proc_wand with "Own"). iIntros "Own !>". rewrite !big_sepL2_sep.
      iDestruct "Own" as "[I [Hp [Hp' [#V #Z]]]]". iDestruct (big_sepL2_pure_1 with "Hp") as %Hsv.
      iDestruct (big_sepL2_pure_1 with "Hp'") as %Hfs. iSplitL "I".
      + iIntros "#†α".
        iAssert ([∗ list] j ↦ x; tπ' ∈ y; tπs, |={lazyB}=> ltype_obownb bk true false false iv lt m (lty_pat lt)
          (lty_rfn lt x ζm (fcode j ++ q)) tπ' d g tid (l +ₗ (j * syn_bsize 𝔄)%nat))%I
          with "[I]" as "I".
        { iApply (big_sepL2_impl with "I"). iIntros "!>" (j x tπ' _ _) "I". by iApply "I". }
        iMod (big_sepL2_fupd with "I") as "I". iModIntro. cbn [ltype_obownb].
        rewrite (array_bnode_rfn (length y) lt (λ p, ltype_obownb bk true false false iv lt m p) y ζm q tπ d g tid l).
        iSplit; [done|]. iExists tπs. by iFrame "I".
      + iExists y, (concat ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs)). iSplit.
        { iPureIntro. cbn [lty_rfn]. rewrite take_ge // drop_ge // /= app_nil_r.
          apply Forall2_lookup=> j. rewrite list_lookup_imap. destruct (y !! j) as [x|] eqn:Hj; rewrite ?Hj /=; [|constructor].
          constructor. destruct (lookup_lt_is_Some_2 tπs j) as [tπ' Htj];
            [rewrite -Hl; by eapply lookup_lt_Some|]. by eapply Hsv. }
        iSplit; [iPureIntro; intros π; rewrite Htπ; by apply (elems_tree_bytes_const y tπs (syn_bsize 𝔄))|].
        iSplit.
        { iIntros "!>" (ty Hty _). rewrite /slice_view. iEval (rewrite big_sepL2_const_sepL_l) in "V". iDestruct "V" as "[_ V']".
          iApply (big_sepL_impl with "V'"). iIntros "!>" (j x _) "Vy".
          rewrite node_view_sized. by iApply (shr_view_slice_ty_eq with "Vy"). }
        iExists ((λ tπ', bt_bytes (tπ' inhabitant)) <$> tπs).
        iSplit; [iPureIntro; split; [done|by apply (elems_tree_bytes_len y tπs)]|].
        iIntros "!>" (ty Hty _). rewrite big_sepL2_fmap_r. iApply (big_sepL2_impl with "Z").
        iIntros "!>" (j x tπ' _ _) "Zy". rewrite node_xgrd_sized. by rewrite (bytes_xgrd_same _ _ _ _ ty).
    - (* A split slice: its parts in parallel. *)
      destruct Hs as (Hlr & Hs1 & Hs2). destruct Hz as [Hz|[Hsh1 Hsh2]];
        [by apply syn_sized_slice in Hz|].
      have Hz' := He 𝔄 eq_refl. have ? : Sized 𝔄 by done.
      iIntros "#LFT #PROPH #UNIQ #W [#Hf1 #Hf2] £ Own".
      iEval (cbn [ltype_obownb]; rewrite (concat_bnode_rfn lt1 lt2 px _ _ y ζm q tπ d g tid l) //) in "Own".
      iDestruct "Own" as (Hpx tπ1 tπ2 Htπ) "(Own1 & Own2)". destruct Hpx as [Hok Hk].
      have F1 : lty_fatb lt1 = false by apply lty_sshapeb_fatb, lty_sshapeb_sshape.
      have F2 : lty_fatb lt2 = false by apply lty_sshapeb_fatb, lty_sshapeb_sshape.
      iEval (rewrite (ltype_bown_nonleaf false lt1 F1)) in "Own1".
      iEval (rewrite (ltype_bown_nonleaf false lt2 F2)) in "Own2".
      iDestruct (lc_split with "£") as "[£1 £2]".
      rewrite /= in Hv.
      iMod (IH1 (lty_shrin_ushrin _ Hs1) (or_intror Hsh1) with "LFT PROPH UNIQ W Hf1 £1 Own1") as "Own1"; [done| |].
      { apply (ptr_valid_range_le _ _ _ Hv). rewrite /= length_take.
        apply Nat.mul_le_mono_r. lia. }
      iMod (IH2 (lty_shrin_ushrin _ Hs2) (or_intror Hsh2) with "LFT PROPH UNIQ W Hf2 £2 Own2") as "Own2"; [done| |].
      { apply (ptr_valid_range_shift _ _ _ _ Hv). rewrite /= length_drop.
        rewrite -Nat.mul_add_distr_r (Nat.add_comm (px_len px (length y))) Nat.sub_add //. }
      iModIntro. iCombine "Own1 Own2" as "Own". iApply (step_fupdN_wand with "Own").
      iIntros "[Own1 Own2]".
      iApply (shr_proc_wand with "[Own1 Own2]"); [by iApply (shr_proc_sep with "Own1 Own2")|].
      iIntros "[[I1 (%y1 & %fb1 & %Hy1 & %Hfb1 & #V1 & (%fbss1 & [%Hc1 %Hn1] & #Z1))]
        [I2 (%y2 & %fb2 & %Hy2 & %Hfb2 & #V2 & (%fbss2 & [%Hc2 %Hn2] & #Z2))]] !>".
      have ? := lty_rfn_sval_exact lt1 Hs1 (or_intror Hsh1) He _ _ _ _ Hy1.
      have ? := lty_rfn_sval_exact lt2 Hs2 (or_intror Hsh2) He _ _ _ _ Hy2. subst y1 y2.
      iSplitL "I1 I2".
      + iIntros "#†α". iMod ("I1" with "†α") as "Own1". iMod ("I2" with "†α") as "Own2".
        iModIntro. cbn [ltype_obownb]. rewrite (concat_bnode_rfn lt1 lt2 px _ _ y ζm q tπ d g tid l) //.
        iSplit; [done|]. iExists tπ1, tπ2.
        rewrite (ltype_bown_nonleaf false lt1 F1) (ltype_bown_nonleaf false lt2 F2). by iFrame.
      + iExists y, (fb1 ++ fb2). iSplit.
        { iPureIntro. rewrite (lty_rfn_sshape lt1) // in Hy1. rewrite (lty_rfn_sshape lt2) // in Hy2.
          cbn [lty_rfn]. rewrite -{5}(take_drop (px_len px (length y)) y). by apply Forall2_app. }
        iSplit; [iPureIntro; intros π; by rewrite Htπ /= Hfb1 Hfb2|].
        iSplit.
        { iIntros "!>" (ty Hty Hsz). rewrite (slice_view_take_drop _ _ _ (px_len px (length y))) //.
          iSplit; [by iApply "V1"|]. iApply "V2"; [|done]. by rewrite Hlr. }
        iExists (fbss1 ++ fbss2).
        iSplit; [iPureIntro; split; [by rewrite concat_app Hc1 Hc2|by apply Forall_app]|].
        iIntros "!>" (ty Hty Hsz). iEval (rewrite -(take_drop (px_len px (length y)) y)).
        iApply (big_sepL2_app with "[] []"); [by iApply "Z1"|].
        iApply (big_sepL2_impl with "[]"); [iApply "Z2"; [|done]; by rewrite Hlr|].
        iIntros "!>" (k x fb _ _) "G". rewrite length_take Nat.min_l //. by rewrite shift_thin_ptr_stride.
    - (* The slice place of an array: the shared views of its elements give its shared
         view. *)
      destruct Hs as (Hnz & Hfold & Hsh & Hs). destruct Hz as [Hz|[]]. have ? : Sized _ := Hz.
      have ? : Sized 𝔄 by done.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own". iDestruct (lc_split 1 with "£") as "[_ £]".
      iEval (rewrite ltype_bown_asslice_sshape //) in "Own". iDestruct "Own" as "[Own Pd]".
      iAssert ⌜thin_ptr_aligned l (syn_align 𝔄)⌝%I as %Hal.
      { iDestruct "Pd" as "[_ %Hal]". by rewrite syn_align_array in Hal. }
      rewrite syn_vbsize_sized // syn_bsize_array in Hv.
      have He' : ∀ ℭ, sliceₛ 𝔄 = sliceₛ ℭ → syn_sized ℭ by intros ? [= <-].
      iMod (IH (lty_shrin_ushrin _ Hs) (or_intror Hsh) with "LFT PROPH UNIQ W Hf £ Own") as "Own";
        [done|by rewrite /= length_array_to_list|].
      iModIntro. iApply (step_fupdN_wand with "Own"). iIntros "Own".
      iApply (shr_proc_wand with "Own"). iIntros "[I (%y' & %fb & %Hy' & %Hfb & #V & (%fbss & [%Hc %Hn] & #Z))] !>".
      have ? := lty_rfn_sval_exact lt Hs (or_intror Hsh) He' _ _ _ _ Hy'. subst y'. iSplitL.
      + iIntros "#†α". iMod ("I" with "†α") as "Own". iModIntro.
        rewrite ltype_bown_asslice_sshape //. iFrame.
      + iExists y, fb. iSplit.
        { iPureIntro. have Hl := length_lty_rfn_sshape lt (array_to_list y) ζm (fcode 0 ++ q) Hsh.
          rewrite length_array_to_list in Hl. rewrite (lty_rfn_sshape lt) // in Hy'.
          cbn [lty_rfn]. rewrite (prfn_sval_struct _ false) fields_sval_parray parray_to_list_set //. }
        iSplit; [done|].
        rewrite node_view_sized node_xgrd_sized /= Hfold. iSplit.
        { iApply shr_view_array_of_slice_view; [done|done|done|].
          iApply "V"; iPureIntro; [done|done]. }
        rewrite Hc. iApply bytes_xgrd_array_r; [done|done|done|].
        iApply "Z"; iPureIntro; [done|done].
    - (* An unfolded union: its valid fields are shared in parallel at the backend of its
         storage, whose slots are lent to [α]. The shared value has the chunks of the
         refinement and the shared values of the fields. The guard of its frozen bytes is
         assembled byte by byte from the guards of the fields and, outside the valid fields, of
         the slots ([guards_big_sepL_mfp]), and from the move rights of the cells of the fields
         ([bytes_frz_g_union_fold_all]). *)
      rewrite foldr_and_hcmap HForall_hlookup_iff in Hs.
      rewrite HForall_hlookup_iff in IH.
      destruct Hz as [Hz|[]]. have ? : Sized _ := Hz. rewrite syn_vbsize_sized // in Hv.
      iIntros "#LFT #PROPH #UNIQ #W #Hf £ Own". iDestruct (lc_split 1 with "£") as "[_ £]".
      set U := lty_fold (UnionLty UL tyl lts).
      set Tl := uftys tyl (hmap (λ _ ol, match ol with Some lt => Some (lty_fold lt) | None => None end) lts).
      have HU : U = union_ty UL Tl by done.
      have HT : ∀ j lt, lts +!! j = Some lt → Tl +!! j = lty_fold lt.
      { intros j lt Hj. by rewrite /Tl uftys_hlookup hmap_hlookup Hj. }
      destruct y as [rc ys]. rewrite lty_rfn_union. case_decide as Hpx; last first.
      { iEval (cbn [ltype_obownb]; rewrite /union_cnode /prfn_dummy) in "Own". by iDestruct "Own" as "[]". }
      cbn [fst snd] in Hpx |- *.
      set rs := uentries_rfn lts ζm q ys.
      have Hrs : ∀ j, rs -!! j = match lts +!! j, ys -!! j with
        | Some lt, Some z => Some (lty_rfn lt z ζm (fcode j ++ q)) | _, _ => None end.
      { intros j. apply uentries_rfn_lookup. }
      have Hsome : ∀ j, is_Some (ys -!! j) ↔ is_Some (lts +!! j).
      { intros j. move: (proj1 (upat_p_eq _ _) Hpx j). done. }
      set p := pat_sum (lty_pat (UnionLty UL tyl lts)).
      have Hp : ∀ j lt, lts +!! j = Some lt → pat_nth p j = lty_pat lt.
      { intros j lt Hj. by rewrite /p /pat_nth /= hcmap_lookup Hj. }
      set cs := hmap (G:=λ 𝔅, option (ucfun 𝔅)) (λ _ ol, match ol with
        | Some lt => Some (λ bk', ltype_obownb bk' true false false false lt m) | None => None end) lts.
      set vm := hcmap (λ _ oc, bool_decide (is_Some oc)) cs.
      have Hvm : ∀ j: fin (length 𝔄l), vm !! fin_to_nat j = Some true ↔ is_Some (lts +!! j).
      { intros j. rewrite /vm hcmap_lookup /cs hmap_hlookup.
        destruct (lts +!! j); simpl; split; intros Hs'; try done; by [eexists|destruct Hs']. }
      have Hrsv : ∀ j, is_Some (rs -!! j) ↔ is_Some (lts +!! j).
      { intros j. rewrite Hrs. have Hsj := Hsome j.
        destruct (lts +!! j), (ys -!! j); split; intros [? Hx]; try discriminate; try by eexists.
        destruct (proj2 Hsj (mk_is_Some _ _ Hx)) as [? ?]. discriminate. }
      have Hnd : NoDup (fin_enum (length 𝔄l)) by apply NoDup_fin_enum.
      have Hexcl : ∀ rs' k, k ∉ union_excl UL 𝔄l (ults_vexcl lts rs').
      { intros rs' k. rewrite union_excl_nil; [apply not_elem_of_nil|].
        apply Forall_lookup_2. intros k' ks Hks. apply ults_vexcl_lookup_inv in Hks as (j & <- & ->).
        have Hsj := Hs j. destruct (lts +!! j) as [lt|] eqn:Ej; [|done].
        destruct Hsj as [_ Hsj]. have Hx : lty_excl lt = [] by apply (lty_shrinb_excl lt true).
        destruct (rs' -!! j); [by apply slty_vexcl_nil|done]. }
      iEval (cbn [ltype_obownb]) in "Own". iEval (rewrite /union_cnode) in "Own".
      iDestruct "Own" as (Hpat Hap γ fbs tπs (Hlen & Hal & Htp & Hfr & Hcp & Htd & Hms & Hxnd) Hγ)
        "(#S & Sl & Cs)".
      rewrite -/cs -/vm in Hpat Hap Htp Hfr Htd Hxnd.
      iAssert (bk_wf (γ :: bk)) as "#W'". { iSplit; [done|]. iFrame "S W". }
      (* The slots, lent to [α]. *)
      iMod (llftl_borrow _ α with "LFT Sl") as "[BorSl InhSl]"; [done|].
      iMod (llftl_bor_guard with "LFT BorSl") as "#GSl"; [done|].
      (* The valid fields, shared in parallel. *)
      pose (Wf := λ (j: fin (length 𝔄l)) (oy: option (~~(𝔄l !!ₗ j))), match oy with
        | Some y' => ⌜(∃ r, rs -!! j = Some r ∧ prfn_sval r y') ∧
            ∀ π, bt_bytes (tπs j π) = bt_bytes (tπs j inhabitant)⌝ ∗
            shr_view α (Tl +!! j) y' d g tid (l +ₗ union_offset UL 𝔄l j) ∗
            bytes_xgrd (llft_alive α) (↑NllftG) 1 (Tl +!! j) (l +ₗ union_offset UL 𝔄l j) y'
              (bt_bytes (tπs j inhabitant))
        | None => ⌜rs -!! j = None⌝ end%I).
      have HWp : ∀ j oy, Persistent (Wf j oy) by intros j [?|]; apply _.
      iDestruct (lc_ultys with "£") as "£s". iCombine "£s Cs" as "Cs". rewrite -big_sepL_sep.
      iMod (big_sepL_shr_proc F α m d _ (λ _ j,
        ([†α] ={lazyB}=∗ uchild (cs +!! j) (γ :: bk) (pat_nth p j) (rs -!! j) (tπs j) d g tid
          (l +ₗ union_offset UL 𝔄l j)) ∗ ∃ oy, Wf j oy)%I with "[] Cs") as "Upd"; [done| |].
      { iApply big_sepL_intro. iIntros "!>" (k j _) "[£ C]".
        rewrite /cs hmap_hlookup /Wf !Hrs. have Hsj := Hs j. have Hsomej := Hsome j.
        destruct (lts +!! j) as [lt|] eqn:Ej; last first.
        { destruct (ys -!! j); [by destruct (proj1 Hsomej (mk_is_Some _ _ eq_refl))|].
          iModIntro. iApply step_fupdN_intro; [done|]. iNext. iApply shr_proc_intro.
          iSplitR; [by iIntros "_ !>"|]. by iExists None. }
        destruct (ys -!! j) as [z|] eqn:Ez; [|by destruct (proj2 Hsomej (mk_is_Some _ _ eq_refl))].
        destruct Hsj as [Hnz Hsj]. have Hzj := Hnz. have ? : Sized _ := Hzj.
        rewrite /uchild (Hp _ _ Ej).
        iDestruct (ultys_cfacts_lookup _ _ _ _ Ej with "Hf") as "#Hfj".
        iMod (IH j lt Ej Hsj (or_introl Hzj) (γ :: bk) false m z ζm (fcode j ++ q) (tπs j) d g tid
          (l +ₗ union_offset UL 𝔄l j) with "LFT PROPH UNIQ W' Hfj £ C") as "Upd".
        { intros ? Heq. rewrite Heq in Hzj. by apply syn_sized_slice in Hzj. }
        { rewrite syn_vbsize_sized //. apply (ptr_valid_range_shift _ _ _ _ Hv).
          rewrite syn_bsize_union. apply union_offset_bound. }
        iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
        iApply (shr_proc_wand with "Upd"). iIntros "[$ (%y' & %fb & %Hy' & %Hfb & V & Z)] !>".
        iExists (Some y'). rewrite (HT j lt Ej) node_view_sized node_xgrd_sized (Hfb inhabitant).
        iFrame "V Z". iPureIntro. split; [by eexists|]. intros π. by rewrite !Hfb. }
      iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros "Upd".
      iApply (shr_proc_wand with "Upd"). iIntros "Upd !>". rewrite big_sepL_sep.
      iDestruct "Upd" as "[Inh Ws0]".
      iDestruct (big_sepL_plist_choice (F:=λ 𝔅, option (~~𝔅)) Wf with "Ws0") as (ys') "#Ws".
      iAssert ⌜∀ j, match ys' -!! j with
        | Some y' => (∃ r, rs -!! j = Some r ∧ prfn_sval r y') ∧
            ∀ π, bt_bytes (tπs j π) = bt_bytes (tπs j inhabitant)
        | None => rs -!! j = None end⌝%I as %Hws.
      { iApply big_sepL_fin_pure. iApply (big_sepL_impl with "Ws"). iIntros "!>" (k j _) "Wj".
        rewrite /Wf. destruct (ys' -!! j); [by iDestruct "Wj" as "[% _]"|done]. }
      have Hys' : ∀ j, is_Some (ys' -!! j) ↔ is_Some (lts +!! j).
      { intros j. rewrite -Hrsv. have Hj := Hws j. destruct (ys' -!! j).
        - destruct Hj as [(r & -> & _) _]. split; intros; by eexists.
        - rewrite Hj. split; by intros [? ?]. }
      (* The bytes of the union. *)
      set FB := bt_bytes (tπ inhabitant).
      have HFB : ∀ π, bt_bytes (tπ π) = FB.
      { intros π. destruct (Htp π) as (HlT & Hsl & Hfk). destruct (Htp inhabitant) as (HlT' & Hsl' & Hfk').
        apply list_eq=> k. destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
        - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hk].
          destruct (proj2 (Hys' j) (proj1 (Hvm j) Hj)) as [y' Hy'].
          have Hc := Hws j. rewrite Hy' in Hc. destruct Hc as [_ Hc].
          pose proof (f_equal (λ bs: list fbyte, bs !! (k - union_offset UL 𝔄l j)%nat) (Hsl j Hj)) as E1.
          pose proof (f_equal (λ bs: list fbyte, bs !! (k - union_offset UL 𝔄l j)%nat) (Hsl' j Hj)) as E2.
          simpl in E1, E2. rewrite /fslice lookup_list_slice decide_True in E1; [|lia].
          rewrite /fslice lookup_list_slice decide_True in E2; [|lia].
          rewrite (_: (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat) in E1 E2; [|lia..].
          by rewrite E1 E2 Hc.
        - have Hf := ufirst_None _ _ _ _ Ej. by rewrite (Hfk k Hf) (Hfk' k Hf). }
      have Hsl : ∀ j: fin (length 𝔄l), is_Some (lts +!! j) →
          list_slice (union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) FB = bt_bytes (tπs j inhabitant).
      { intros j Hj. destruct (Htp inhabitant) as (_ & Hs' & _). apply (Hs' j). by apply Hvm. }
      have HlFB : length FB = union_size UL 𝔄l.
      { destruct (Htp inhabitant) as (HlT & _ & _). by rewrite /FB HlT Hlen. }
      have Hrc : rc = union_fchunks UL 𝔄l FB.
      { rewrite /FB (proj1 Hcp inhabitant) prfn_uchunks_sval //.
        intros j r Hr. have Hj := Hws j. destruct (ys' -!! j) as [y'|].
        - destruct Hj as [(r' & Hr' & Hy) _]. rewrite Hr in Hr'. injection Hr' as <-. by exists y'.
        - by rewrite Hj in Hr. }
      (* The guard of the plain bytes, byte by byte. *)
      iAssert ([∗ list] k ↦ fb ∈ FB, @[α] &&{↑NllftG; 1}&&> gfb (l +ₗ k) fb)%I as "#GB".
      { iApply big_sepL_intro. iIntros "!>" (k fb Hk).
        destruct (ufirst UL 𝔄l vm k) as [j|] eqn:Ej.
        - destruct (ufirst_Some _ _ _ _ _ Ej) as [Hj Hkj].
          have Hlj := proj1 (Hvm j) Hj.
          destruct (proj2 (Hys' j) Hlj) as [y' Hy'].
          have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
          iDestruct (big_sepL_lookup with "Ws") as "Wj"; [done|]. rewrite /Wf Hy'.
          iDestruct "Wj" as "(_ & _ & _ & Gj)".
          iApply (guards_weaken_rhs_wand with "Gj"). iIntros "!> B".
          rewrite bytes_frz_g_split. iDestruct "B" as "[Bs Bg]".
          have Hk' : bt_bytes (tπs j inhabitant) !! (k - union_offset UL 𝔄l j)%nat = Some fb.
          { rewrite -(Hsl j Hlj) lookup_list_slice decide_True; [|lia].
            by rewrite (_: (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat); [|lia]. }
          iDestruct (big_sepL_lookup_acc with "Bs") as "[B Bs]"; [exact Hk'|].
          rewrite shift_thin_ptr_assoc_nat (_: (union_offset UL 𝔄l j + (k - union_offset UL 𝔄l j) = k)%nat); [|lia].
          iFrame "B". iIntros "B". iFrame "Bg". by iApply "Bs".
        - have Hk1 : (k + 1 ≤ length fbs)%nat.
          { apply lookup_lt_Some in Hk. rewrite HlFB -Hlen in Hk. lia. }
          iDestruct (bkslots_grd_gfbytes _ _ _ γ bk l fbs _ k 1 with "W' GSl") as "G1";
            [solve_ndisj|done| |].
          { intros k' Hk'. rewrite /uslots decide_False; [by eexists|]. apply Hexcl. }
          destruct (Htp inhabitant) as (_ & _ & Hfk).
          have Hfb : fbs !! k = Some fb by rewrite -(Hfk k (ufirst_None _ _ _ _ Ej)).
          rewrite /list_slice (drop_S _ _ _ Hfb) /= take_0 /gfbytes big_sepL_singleton
            ?shift_thin_ptr_0 ?Nat.add_0_r.
          iApply (lguards_weaken_later with "G1"). lia. }
      iDestruct (guards_big_sepL_mfp _ _ _ (λ k fb, gfb (l +ₗ k) fb) (λ k _ k', k' = l +ₗ k)
        with "GB") as "GB'"; [intros; apply mfp_gfb|..].
      { intros i j _ _ k Hij _ _ -> Heq. apply shift_thin_ptr_inj in Heq. lia. }
      (* The guard of the move rights of the cells of the fields. *)
      pose (Ψg := (λ j: fin (length 𝔄l), match ys' -!! j with
        | Some y => bytes_frz_g (Tl +!! j) (l +ₗ union_offset UL 𝔄l j) y (bt_bytes (tπs j inhabitant))
        | None => True end%I) : fin (length 𝔄l) → iProp Σ).
      iAssert ([∗ list] j ∈ fin_enum (length 𝔄l), @[α] &&{↑NllftG; 1}&&> Ψg j)%I as "#GC".
      { iApply (big_sepL_impl with "Ws"). iIntros "!>" (k j _) "Wj". rewrite /Wf /Ψg.
        destruct (ys' -!! j) as [y'|]; [|iApply guards_true].
        iDestruct "Wj" as "(_ & _ & _ & Gj)". iEval (rewrite bytes_frz_g_split) in "Gj".
        iApply (guards_weaken_rhs_sep_r with "Gj"). }
      iDestruct (guards_big_sepL_mfp _ _ _ (λ _ j, Ψg j)
        (λ _ j k, is_Some (ys' -!! j) ∧ ¬ syn_nocell (𝔄l !!ₗ j) ∧
          lrange (l +ₗ union_offset UL 𝔄l j) (syn_bsize (𝔄l !!ₗ j)) k) with "GC") as "GC'".
      { intros i j _. rewrite /Ψg. destruct (ys' -!! j) as [y'|] eqn:Ey; [|apply mfp_pers; apply _].
        have Hlj := proj1 (Hys' j) (mk_is_Some _ _ Ey). destruct Hlj as [lt Ej].
        have Hsj := Hs j. rewrite Ej in Hsj. destruct Hsj as [Hnz _].
        eapply mfp_mono; [|by apply mfp_bytes_frz_g_syn].
        iIntros "_ !%". intros k [Hn Hk]. split; [by eexists|done]. }
      { intros i i' j j' k Hii Hi Hi' (Hsj & Hnj & Hkj) (Hsj' & _ & Hkj').
        have Hjj : j ≠ j'. { intros ->. apply Hii. by eapply NoDup_lookup. }
        have Hv1 := proj2 (Hvm j) (proj1 (Hys' j) Hsj).
        have Hv2 := proj2 (Hvm j') (proj1 (Hys' j') Hsj').
        apply (lrange_disj l _ _ _ _ (Hap j j' Hjj Hv1 Hv2 Hnj) k); [done|done]. }
      iDestruct (guards_mfpk_sep with "GB' GC'") as "G3"; [apply mfpk_gfbytes| |].
      { apply mfpk_big_sepL. intros k j _. rewrite /Ψg. destruct (ys' -!! j);
          [apply mfpk_bytes_frz_g|apply mfpk_pers; apply _]. }
      iAssert (@[α] &&{↑NllftG; 1}&&> bytes_frz U l (rc, ys') FB)%I as "#GU".
      { iApply (guards_weaken_rhs_point with "G3").
        { rewrite bytes_frz_g_split. apply point_prop_sep; [apply (mfpk_point _ true), mfpk_gfbytes|].
          apply (mfpk_point _ false), mfpk_bytes_frz_g. }
        rewrite bytes_frz_g_split. iIntros "[$ Gs]". rewrite Hrc HU.
        iAssert ⌜∀ j y, ys' -!! j = Some y → is_Some (syn_fval y)⌝%I as %Hfv.
        { iIntros (j y Hy). have Hin := elem_of_fin_enum j. apply elem_of_list_lookup in Hin as [i Hi].
          iDestruct (big_sepL_lookup with "Gs") as "Gj"; [done|]. rewrite /Ψg Hy.
          iDestruct (bytes_frz_g_fval with "Gj") as %[fv Hfv]. iPureIntro. exists fv.
          by rewrite (ty_fval_eq (Tl +!! j)). }
        iApply (bytes_frz_g_union_fold_all with "[Gs]").
        + done.
        + done.
        + intros k fb Hk Hn. destruct (Htp inhabitant) as (_ & _ & Hfk).
          have Hf : ufree UL 𝔄l vm k.
          { intros j Hj. apply Hn. by apply Hys', Hvm. }
          rewrite /FB (Hfk k Hf) in Hk. by apply (proj1 Hfr k fb Hk).
        + intros i' j Hij Hi' Hj Hc. apply Hap; [done|by apply Hvm, Hys'|by apply Hvm, Hys'|done].
        + done.
        + iApply (big_sepL_impl with "Gs"). iIntros "!>" (k j _) "Gj". rewrite /Ψg.
          destruct (ys' -!! j) as [y|] eqn:Hy; rewrite /= ?Hy /=; [|done].
          rewrite bytes_frz_g_gcont_g_ex.
          iDestruct "Gj" as (fv Hfv') "[_ Gc]". rewrite -(ty_fval_eq (Tl +!! j)) in Hfv'. rewrite Hfv' /=.
          rewrite -(ty_mty_eq (Tl +!! j)) (Hsl j); [done|]. by apply Hys'. }
      iSplitL "Inh InhSl".
      + iIntros "#†α". iMod (fupd_mask_mono with "(InhSl †α)") as ">Sl"; [apply lazyB_Nllft|].
        iAssert (|={lazyB}=> [∗ list] j ∈ fin_enum (length 𝔄l), uchild (cs +!! j) (γ :: bk)
          (pat_nth p j) (rs -!! j) (tπs j) d g tid (l +ₗ union_offset UL 𝔄l j))%I with "[Inh]" as ">Cs".
        { iApply big_sepL_fupd. iApply (big_sepL_impl with "Inh"). iIntros "!>" (k j _) "I".
          by iApply "I". }
        iModIntro. cbn [ltype_obownb]. rewrite /union_cnode. iSplit; [done|]. iSplit; [done|].
        iExists γ, fbs, tπs. iFrame "S Sl Cs". iPureIntro. done.
      + iExists (rc, ys'), FB. iSplit.
        { iPureIntro. apply prfn_sval_union_entries. intros j. have Hj := Hws j.
          destruct (ys' -!! j); [by destruct Hj as [? _]|done]. }
        iSplit; [done|]. rewrite node_view_sized node_xgrd_sized shr_view_sized.
        iSplit; [iSplit|].
        * iSplit; [by rewrite ty_bsize_eq|]. iExists FB.
          iApply (lguards_weaken_later with "GU"). lia.
        * rewrite HU. iApply union_ty_shr_all. iApply (big_sepL_impl with "Ws").
          iIntros "!>" (k j _) "Wj". rewrite /Wf. destruct (ys' -!! j) as [y'|]; [|done].
          iDestruct "Wj" as "(_ & [_ $] & _)".
        * iSplit; [by rewrite ty_bsize_eq|]. done.
  Qed.

End shrin_share.

(** * The compound share rule *)

Section share_comp.
  Context `{!typeG Σ}.

  (** A compound node is [False] at an unstructured refinement. *)
  Lemma ltype_bown_cpd_inr {iv: bool} {o} bk v {𝔄} (lt: lty 𝔄) m p r tπ d g tid l :
    lty_is_cpd lt → lty_openedb lt = false →
    ltype_obownb bk o false v iv lt m p r tπ d g tid l ⊢ ⌜prfn_inr r⌝.
  Proof.
    intros Hc Ho. destruct r as [lr|rs]; [|by iIntros]. iIntros "H".
    destruct lt; try done; simpl in Hc |- *; try (by iDestruct "H" as "[]").
    all: try (rewrite Hc /=; by iDestruct (shrblk_bnode_inl with "H") as "[]").
    all: try (by iDestruct "H" as (?) "[_ []]").
    all: rewrite Hc /union_cnode; by iDestruct "H" as "[]".
  Qed.

  (** The share of a sized compound place as a whole (as [share_wp_b]: the pointer to the hole
      for [b], its address otherwise, or for [t] the pair of either and its flag [aligned]), at a shared value related to the value of the place by
      [prfn_sval]: the depths and indices of the nested unique borrows are those of their
      bodies. *)
  Definition share_wp_u {𝔅 𝔄} (t b: bool) (E: elctx) (L: llctx) (p: path) (K: pctx 𝔅 𝔄) (α: lft)
      (lt lt': lty 𝔅) (k: nat) : Prop :=
    ∀ tid x₀ ζm D v,
      eval_path p = Some v → lty_wf (pctx_plug K lt) →
      llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      llctx_interp L -∗ ⧖D -∗ ⧗(S (S D)) -∗ ⧗k -∗ £k -∗ ⧗(lty_vnrc (pctx_plug K lt)) -∗
      vroot_own (pctx_plug K lt) (pctx_vrfn K x₀ ζm (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)))
        D tid v -∗
      WP pe_eval t b (pctx_place K (PEVal p)) @ ⊤ ∖ ↑advN {{ w,
        ⌜w = pe_tres t false (pctx_vloc K (lty_size lt) x₀) PMThin⌝ ∗ llctx_interp L ∗
        (∃ y, ⌜prfn_sval (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) y⌝ ∗
          tctx_elt_interp tid
            (MLitV (ptr_value (pctx_vloc K (lty_size lt) x₀) (syn_pmeta (pctx_get K x₀))) ◁ᵥ
              &shr{α} (lty_fold lt)) (pctx_vloc K (lty_size lt) x₀, y)) ∗
        tctx_elt_interp tid (p ◁ₗ pctx_plug K lt') (x₀, ζm) }}.

  (** The hole of a place below no shared reference is aligned to the static alignment of its
      type ([pctx_vptrs_aligned]). *)
  Lemma pctx_vbptrs_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoShr K} n x bss :
    pctx_sized K → pctx_vbptrs K n x bss -∗ ⌜thin_ptr_aligned (pctx_vloc K n x) (syn_align 𝔅)⌝.
  Proof. iIntros (?) "P". iApply pctx_vptrs_aligned; [done|]. by iApply pctx_vbptrs_vptrs. Qed.

  (** Sharing a compound place below no shared reference and no resolved unique borrow as a
      whole ([lty_shrok]), in [Owned] mode or at the whole referent of a unique borrow (its
      body, [vroot_bacc_cpd]): it becomes [ShrBlocked lt α]. Each of the [lty_scnt lt] steps
      before the share gives a receipt (for the node below a unique borrow, [lty_num_receipts]) and a
      credit (for the inheritance of a leaf in [Owned 0] mode). *)
  Lemma type_share_vplace_noshr_ucomp {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) α (t b: bool) :
    lty_leafb lt = false → lty_is_cpd lt → lty_ushrin lt → lty_shr_bor_ok E L α lt →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp_u t b E L p K α lt (ShrBlocked lt α) (lty_scnt lt).
  Proof.
    intros Hlb Hc Hs Hok Inclα Alv tid x₀ ζm D v Hp Hwf.
    have Hz : syn_sized 𝔅 by rename select (Sized _) into Hz'; exact Hz'.
    have Hn : lty_ofty lt = false by destruct lt.
    have Hsn : ¬ lty_snode lt by intros ?; by apply (lty_snode_sized lt).
    have Ho : lty_openedb lt = false by destruct lt.
    have He : ∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ.
    { intros ? ->. by apply syn_sized_slice in Hz. }
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ ⧗s £s ⧗p Own".
    rewrite (syn_pmeta_sized _ sized). have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (lty_shr_bor_ok_cfacts with "L E") as "#Facts"; [done|].
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + (D + (D + D)))
      with "£") as "[£a [£o [£m £d]]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & #Wf & H & P & #UI & Cl)"; [done|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_cmode_le K x₀.
    set mh := pctx_cmode K x₀.
    set lK := pctx_vloc K (lty_size lt) x₀.
    set r := lty_rfn lt y ζm (pctx_vpath K).
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_aligned K with "P") as %HalK; [exact (pctx_sized_of_wfg K _ _ sized Hwf)|].
    (* The node at its byte tree, and its facts. *)
    iEval (rewrite ltype_obown_split (lty_shrin_otoks true) //) in "H". iDestruct "H" as "[H _]".
    have [Hbu _] := lty_shrin_bok true lt Hs He.
    have Hbok : lty_uniq_bor_ok UIn lt by apply Hbu.
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_dep_gen true lt _ false false _ mh _ r tπ dh gh tid lK)
      with "H") as "[H %Hd]".
    have Hk : UIn ≠ UNone by discriminate.
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_gen true lt _ UIn false _ mh (lty_pat lt) r tπ dh gh tid lK
      Hk Hbok (lty_rok_rfn _ _ _ _)) with "H") as "[H %Hpin]".
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_cpd_inr _ false lt mh _ r tπ dh gh tid lK Hc Ho)
      with "H") as "[H %Hinr]".
    have Hobs : prfn_mobs r ∗ ltype_obownb bkh true false false (pctx_hinv K false) lt mh (lty_pat lt) r tπ dh gh tid lK ⊢
      ▷^mh ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.
    { iIntros "[Mo N]". iApply (ltype_bown_obs_gen with "Mo N"); [done|done|apply lty_rok_rfn]. }
    iDestruct (bi.persistent_entails_r _ _ Hobs with "[$H]") as "[[_ H] Obs]".
    { by iApply prfn_mobs_sized. }
    iDestruct (lc_weaken mh with "£o") as "£o"; [lia|].
    iMod (lc_fupd_elim_laterN with "£o Obs") as ">#Obs".
    (* The address of the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog _ K (lty_size lt) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Share the contents of the hole. *)
    iMod (shrin_share _ α with "LFT PROPH UNIQ Wf Facts £s H") as "Upd";
      [solve_ndisj|done|by left|done|by rewrite syn_vbsize_sized|].
    iDestruct (lc_weaken mh with "£m") as "£m"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£m Upd") as "Upd".
    iMod ("Upd" with "[%] Hα H2") as "Upd"; [apply _|].
    iDestruct (lc_weaken dh with "£d") as "£d"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">(H2 & Inh & #V)".
    iDestruct "V" as (y' fbs Hy' Hfb) "[#V #Z]".
    iAssert (ltype_obownb bkh false false false (pctx_hinv K false) (ShrBlocked lt α) mh (lty_pat (ShrBlocked lt α)) r tπ dh gh tid lK)
      with "[Inh]" as "Own".
    { rewrite /= Hn /=. iSplit; [iFrame "Obs"; iPureIntro; split_and!; try done; by left|]. iSplit.
      - iExists y', fbs. iSplit; [done|]. iSplit; [done|].
        rewrite node_view_sized node_xgrd_sized vbytes_xgrd_sized. by iFrame "V Z".
      - iIntros "#†". iMod ("Inh" with "†") as "H". iModIntro. iExists dh, gh. by iFrame. }
    iMod ("Cl" $! (ShrBlocked lt α) r dh gh D tπ
      with "[%] [%] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P [Own]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [done|]. apply lty_wfg_shrblk_intro; [done|done|done|done|].
      by apply lty_wf_plug. }
    { done. }
    { by intros. }
    { rewrite /= Hn. apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { iRight. rewrite /pat_mix. iApply big_sepL_intro. iIntros "!>" (i β Hi).
      destruct i as [|i]; simpl in Hi; [injection Hi as <-|].
      - iRight. iApply big_sepL_intro. iIntros "!>" (j κ Hj). iApply (llftl_incl_trans with "Inclα").
        iApply pctx_blft_incl; [apply pctx_no_shr_holds|by eapply elem_of_list_lookup_2].
      - iLeft. iPureIntro. split; [by eapply elem_of_list_lookup_2|]. simpl. set_solver. }
    { done. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists y'. iSplit; [done|]. iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|by eapply syn_val_at_thin_ptr_valid].
      iFrame "⧖".
      destruct D as [|D']; [lia|].
      iEval (rewrite node_view_sized shr_view_sized) in "V". iDestruct "V" as "(GPt & Shr)".
      iApply (shr_bor_own_intro with "[] Shr"); [lia|lia|by rewrite ty_bsize_eq|by rewrite ty_align_eq|].
      iApply (bytes_grd_later_mono with "GPt"). lia. }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗s]").
    { eapply lty_wf_plug_change; [done| |done]. apply lty_wfg_shrblk_intro; [done|done|done|done|].
      by apply lty_wf_plug. }
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗s]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug.
      have := lty_scnt_cpd lt Hs Hz Hc Hlb. cbn [lty_num_receipts]. destruct (pctx_vne K); simpl; lia. }
    done.
  Qed.
  Lemma type_share_vplace_noshr_comp {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) α :
    lty_leafb lt = false → lty_is_cpd lt → lty_shrok E L α lt →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α lt (lty_fold lt) (ShrBlocked lt α) (lty_scnt lt).
  Proof.
    intros Hlb Hc [Hs Hok] Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    have Hz : syn_sized 𝔅 by rename select (Sized _) into Hz'; exact Hz'.
    have He : ∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ by intros ? ->; apply syn_sized_slice in Hz.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ ⧗s £s ⧗p Own".
    iApply (wp_wand with "[-]").
    { iApply (type_share_vplace_noshr_ucomp E L p K lt α t b Hlb Hc (lty_shrin_ushrin _ Hs) Hok Inclα Alv
        with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗s £s ⧗p Own"); done. }
    iIntros (w) "(-> & $ & (%y & %Hy & S) & $)".
    iSplitR; [iPureIntro; rewrite (syn_pmeta_sized _ sized); by destruct t, b|].
    by rewrite (lty_rfn_sval_exact lt Hs (or_introl Hz) He _ _ _ _ Hy).
  Qed.

  (** Along a tail path, the hole is aligned if the root is. *)
  Lemma pctx_fat_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) b n x l :
    pctx_fat K b = true → thin_ptr_aligned l (syn_align 𝔄) →
    thin_ptr_aligned (pctx_thin_ptr K n x l) (syn_align 𝔅).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]
      in x, l |- *; simpl; try done; [|by apply IH].
    destruct u; [|done]. destruct la; [|by rewrite andb_false_r]. simpl. intros Hf Hal.
    apply IH; [done|]. by apply thin_ptr_aligned_tstruct_tail.
  Qed.

  (** An unsized hole on a tail path below the last pointer step ([pctx_ltail]) is aligned:
      the referent of that pointer is ([vptr_ok]). *)
  Lemma pctx_ptrs_ltail_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_ltail K = true → syn_sized 𝔅 = false →
    pctx_ptrs K n x l -∗ ⌜thin_ptr_aligned (pctx_thin_ptr K n x l) (syn_align 𝔅)⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n' ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in x, l |- *;
      simpl; intros Ht Hs; try done;
      try (iIntros "Ptrs"; by iApply IH); try (iIntros "(_ & Ptrs)"; by iApply IH).
    - iIntros "(_ & _ & Vp & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IH].
      iDestruct (vptr_ok_salign with "Vp") as %Ha. iPureIntro. by apply (pctx_fat_aligned K true).
    - iIntros "(_ & _ & Vp & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IH].
      apply andb_prop in Hf as [_ Hf].
      iDestruct (vptr_ok_salign with "Vp") as %Ha. iPureIntro. by apply (pctx_fat_aligned K true).
  Qed.

  Lemma pctx_vptrs_ltail_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x :
    pctx_ltail K = true → syn_sized 𝔅 = false →
    pctx_vptrs K n x -∗ ⌜thin_ptr_aligned (pctx_vloc K n x) (syn_align 𝔅)⌝.
  Proof.
    rename select (PctxVRoot K) into HR. intros Ht Hs.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|];
      try done; simpl in *.
    - iIntros "(_ & Vp & P)". apply orb_prop in Ht as [Hf|Ht];
        [|by iApply (pctx_ptrs_ltail_aligned with "P")].
      iDestruct (vptr_ok_salign with "Vp") as %Ha. iPureIntro. by apply (pctx_fat_aligned K true).
    - iIntros "(_ & Vp & P)". apply orb_prop in Ht as [Hf|Ht];
        [|by iApply (pctx_ptrs_ltail_aligned with "P")].
      apply andb_prop in Hf as [_ Hf].
      iDestruct (vptr_ok_salign with "Vp") as %Ha. iPureIntro. by apply (pctx_fat_aligned K true).
  Qed.

  (** The fat holes at which a slice place can be shared as a whole: the whole referent of the
      innermost unique borrow (aligned by the facts of its body, [cpd_meta], given by
      [vroot_bacc_cpd_fat]) and the holes on a tail path below the last pointer step
      ([pctx_ltail]: the pointee of a box at any depth, the tail of a struct with an unsized
      tail there or in the referent of a unique borrow; aligned by the facts of that pointer,
      [pctx_vptrs_ltail_aligned]). *)
  Definition pctx_falign {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    pctx_uend K ≠ None ∨ pctx_ltail K = true.

  Lemma pctx_falign_uvfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} : pctx_falign K → pctx_uvfat K = true.
  Proof.
    rewrite /pctx_uvfat. intros [Hu|Ht]; [by destruct (pctx_uend K)|].
    rewrite (pctx_ltail_uend K Ht). by apply pctx_ltail_vfat.
  Qed.

  (** Below no shared reference and no whole referent of a unique borrow, a hole at a fat
      position (from the last pointer, [pctx_hfat]) is at a fat position of the root or on a
      tail path. *)
  Lemma pctx_hfat_ltail {𝔅 𝔄} (K: pctx 𝔅 𝔄) v :
    pctx_no_shr K → pctx_uend K = None → pctx_hfat K v = true →
    pctx_fat K v = true ∨ pctx_ltail K = true.
  Proof.
    induction K in v |- *; simpl; intros Hn Hu Hh; try done; [by left|..].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [|by right].
      destruct (u && hnilb _ && v) eqn:Hb; [|by rewrite pctx_fat_false in Hf].
      apply andb_prop in Hb as [Hb Hv]. rewrite Hb. left. by subst v.
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; right; by rewrite ?Hf ?Ht ?orb_true_r.
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - assert (pctx_uend K = None ∧ pctx_holeb K = false) as [Hu' Hb].
      { destruct K; try done; split; done. }
      destruct (IHK _ Hn Hu' Hh) as [Hf|Ht]; right; by rewrite Hb ?Hf ?Ht ?orb_true_r.
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by left|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
    - destruct (IHK _ Hn Hu Hh) as [Hf|Ht]; [by rewrite pctx_fat_false in Hf|by right].
  Qed.

  (** A hole at a fat position of the root pointer is the whole referent of a unique borrow or
      on a tail path. *)
  Lemma pctx_uvfat_falign {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoShr K} :
    pctx_uvfat K = true → pctx_falign K.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HN.
    rewrite /pctx_uvfat /pctx_falign. destruct (pctx_uend K) eqn:Hu; [by left|]. intros Hv. right.
    destruct K as [| |? ? ? n' K| |? ? κ K| | | | | | | | | |]; try done; simpl in *.
    - destruct (pctx_hfat_ltail K true HN Hu Hv) as [Hf|Ht]; by rewrite ?Hf ?Ht ?orb_true_r.
    - destruct K; try done; simpl in Hv;
        destruct (pctx_hfat_ltail _ true HN Hu Hv) as [Hf|Ht]; by rewrite /= ?Hf ?Ht ?orb_true_r.
  Qed.

  (** A position that is not a part of a slice place, nor in the referent of a resolved unique
      borrow, nor at a part of a slice place below a unique borrow. *)
  Local Definition wpos_fok (s: wpos) : Prop :=
    wp_part s = false ∧ wp_res s = false ∧ wp_uk s ≠ UESl.

  Local Lemma pctx_fat_gpos_fok {𝔅 𝔄} (K: pctx 𝔅 𝔄) b s :
    pctx_fat K b = true → wpos_fok s → wpos_fok (pctx_gpos K s).
  Proof.
    induction K in s |- *; simpl; try done; [|intros ? [? [? ?]]; apply IHK; [done|]; by split_and!].
    intros [_ Hf]%andb_prop _. apply IHK; [done|]. rewrite /wpos_fok /=. split_and!; [done|done|].
    rewrite /uk_field. by destruct (wp_uk s), u, (hnilb la).
  Qed.

  Local Lemma pctx_ltail_gpos_fok {𝔅 𝔄} (K: pctx 𝔅 𝔄) s :
    pctx_ltail K = true → wpos_fok (pctx_gpos K s).
  Proof.
    induction K in s |- *; simpl; intros Ht; try done; try by apply IHK.
    - apply orb_prop in Ht as [Hf|Ht]; [|by apply IHK]. apply (pctx_fat_gpos_fok K true); [done|].
      rewrite /wpos_fok /=. split_and!; [done|done|]. rewrite /uk_own. by destruct (wp_uk s).
    - apply orb_prop in Ht as [Hf|Ht]; [|by apply IHK]. apply andb_prop in Hf as [_ Hf].
      apply (pctx_fat_gpos_fok K true); [done|].
      rewrite /wpos_fok /=. split_and!; [done|done|]. rewrite /uk_uniq. by destruct (wp_view s).
  Qed.

  Lemma pctx_falign_pos {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} :
    pctx_falign K →
    wp_part (pctx_pos K) = false ∧ wp_res (pctx_pos K) = false ∧ wp_uk (pctx_pos K) ≠ UESl.
  Proof.
    rewrite /pctx_pos. intros [Hu|Ht].
    - destruct (pctx_uend K) as [κ|] eqn:Hu'; [|done].
      destruct (pctx_gpos_uend_child K κ wpos_top Hu') as (? & ? & Hk). split_and!; [done|done|].
      by destruct Hk as [->|[->| ->]].
    - by apply pctx_ltail_gpos_fok.
  Qed.

  Lemma pctx_falign_ptail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_falign K → pctx_ptail K false.
  Proof.
    intros [Hu|Ht].
    - destruct (pctx_uend K) as [κ|] eqn:Hu'; [|done]. by eapply pctx_uend_ptail.
    - by apply pctx_ltail_ptail.
  Qed.

  Lemma pctx_falign_vptrs_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x :
    pctx_falign K → pm_valid (pctx_vrmeta K x) →
    pctx_vptrs K n x -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x))⌝.
  Proof.
    intros [Hu|Ht] Hpm.
    - destruct (pctx_uend K) as [κ|] eqn:Hu'; [|done]. by iApply (pctx_vptrs_uend_valid K κ).
    - iIntros "P". by iDestruct (pctx_vptrs_ltail_valid K with "P") as %[? _].
  Qed.

  Lemma pctx_vbptrs_ltail_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x bss :
    pctx_ltail K = true → syn_sized 𝔅 = false →
    pctx_vbptrs K n x bss -∗ ⌜thin_ptr_aligned (pctx_vloc K n x) (syn_align 𝔅)⌝.
  Proof. iIntros (??) "P". iApply pctx_vptrs_ltail_aligned; [done..|]. by iApply pctx_vbptrs_vptrs. Qed.

  (** On a tail path from an aligned root at a valid range, the hole has the alignment fact of
      the root (for a trait-object hole, the tail of a struct is aligned at its offset at the
      metadata of the struct, [tail_vfacts_field]). *)
  Lemma vptr_ok_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) b n x l :
    pctx_fat K b = true → ptr_valid_range l (syn_vbsize x) →
    vptr_ok l x -∗ vptr_ok (pctx_thin_ptr K n x l) (pctx_get K x).
  Proof.
    intros Hf Hl. destruct (decide (syn_kind 𝔅 = MKVtable)) as [Hk|Hk].
    2: { iIntros "#Vp". iDestruct (vptr_ok_salign with "Vp") as %Ha.
      rewrite (vptr_ok_nodyn (pctx_thin_ptr K n x l) (pctx_get K x)) //.
      iPureIntro. by apply (pctx_fat_aligned K b). }
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH| |𝔅 𝔄s ltS0 pxS wS K IH]
      in x, l, Hf, Hl, Hk |- *; simpl in Hf |- *; try done.
    - by iIntros "$".
    - destruct u; [|done]. destruct la; [|by rewrite andb_false_r in Hf].
      simpl in Hf. destruct (pctx_fat_true K b Hf) as [Hk' _]. rewrite Hk in Hk'.
      iIntros "#Vp".
      iDestruct (tail_vfacts_field L true 𝔄lb 𝔄f [] +[] x true l with "[]") as "#T".
      { by iApply tail_vfacts_intro. }
      iDestruct (tail_vfacts_vtable with "T") as "[Vp' %Hl']"; [done|].
      by iApply IH.
    - by apply IH.
  Qed.

  (** An unsized hole on a tail path below the last pointer step has the alignment fact of its
      value. *)
  Lemma pctx_ptrs_ltail_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_ltail K = true → pctx_ptrs K n x l -∗ vptr_ok (pctx_thin_ptr K n x l) (pctx_get K x).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n' ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in x, l |- *;
      simpl; intros Ht; try done;
      try (iIntros "Ptrs"; by iApply IH); try (iIntros "(_ & Ptrs)"; by iApply IH).
    - iIntros "(_ & %Hv & #Vp & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IH].
      by iApply (vptr_ok_fat K true).
    - iIntros "(_ & [%Hv _] & #Vp & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IH].
      apply andb_prop in Hf as [_ Hf]. by iApply (vptr_ok_fat K true).
  Qed.

  Lemma pctx_vbptrs_ltail_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoShr K} n x bss :
    pctx_ltail K = true →
    pctx_vbptrs K n x bss -∗ vptr_ok (pctx_vloc K n x) (pctx_get K x).
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HN.
    iIntros (Ht) "P". iDestruct (pctx_vbptrs_vptrs with "P") as "P". revert Ht.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|];
      try done; simpl in *; intros Ht.
    - iDestruct "P" as "(%Hv & #Vp & P)". apply orb_prop in Ht as [Hf|Ht];
        [by iApply (vptr_ok_fat K true)|by iApply (pctx_ptrs_ltail_vptr with "P")].
    - iDestruct "P" as "([%Hv _] & #Vp & P)". apply orb_prop in Ht as [Hf|Ht];
        [|by iApply (pctx_ptrs_ltail_vptr with "P")].
      apply andb_prop in Hf as [_ Hf]. by iApply (vptr_ok_fat K true).
  Qed.

  (** The hole of such a position has the alignment fact of its value. *)
  Lemma pctx_vbptrs_falign_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxNoShr K} n x bss :
    pctx_falign K →
    pctx_vbptrs K n x bss -∗ vptr_ok (pctx_vloc K n x) (pctx_get K x).
  Proof.
    intros [Hu|Ht].
    - destruct (pctx_uend K) as [κ|] eqn:Hu'; [|done]. by apply (pctx_vbptrs_uend_vptr K κ).
    - by apply pctx_vbptrs_ltail_vptr.
  Qed.

  Lemma pctx_falign_vbptrs_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x bss :
    pctx_falign K → pm_valid (pctx_vrmeta K x) →
    pctx_vbptrs K n x bss -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x))⌝.
  Proof. iIntros (??) "P". iApply pctx_falign_vptrs_valid; [done..|]. by iApply pctx_vbptrs_vptrs. Qed.

  (** The guards of the frozen bytes of the fields of a struct, at the offsets of two parts. *)
  Lemma fields_frz_grd_app G F n {𝔄lb 𝔄la} l offsets1 offsets2 (tb: typel 𝔄lb) (ta: typel 𝔄la) xs1 xs2 :
    length offsets1 = length 𝔄lb →
    fields_frz_grd G F n l (offsets1 ++ offsets2) (tb h++ ta) (papp xs1 xs2) ⊣⊢
      fields_frz_grd G F n l offsets1 tb xs1 ∗ fields_frz_grd G F n l offsets2 ta xs2.
  Proof.
    revert offsets1 xs1. induction tb as [|𝔄 𝔄lb ty tb IH]; intros offsets1 xs1 Hl.
    { destruct offsets1; [|done]. by rewrite /= left_id. }
    destruct offsets1 as [|o offsets1]; [done|]. destruct xs1 as [x xs1]. simpl in Hl |- *.
    rewrite IH; [|lia]. by rewrite assoc.
  Qed.

  (** The guard of the frozen bytes of a struct with a slice tail, from the guards of those of its
      head fields, of its tail and of its padding (at its sized instance, [bytes_grd_struct_r]). *)
  Lemma vbytes_grd_tstruct_r {𝔄l 𝔅} `{!Sized 𝔅} G F n L (tyl: typel 𝔄l) (ty: type 𝔅) l
      (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) :
    ptr_valid_range l (syn_vbsize x) →
    fields_frz_grd G F n l (tstruct_lay L 𝔄l).(sl_offsets) tyl (psepl x) -∗
    vbytes_grd G F n (slice_ty ty) (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅)) (plast x) -∗
    (∃ bs, G &&{F; n}&&> struct_vpad_at L true (𝔄l ++ [sliceₛ 𝔅]) (syn_pmeta x) l bs) -∗
    vbytes_grd G F n (tstruct_ty L (tyl h++ +[slice_ty ty])) l x.
  Proof.
    iIntros (Hv) "Fh Ft (%bs & #Pd)".
    iDestruct (vbytes_grd_valid with "Ft") as %Hvtable.
    set n0 := length (plast x).
    have ? : ArrayLen n0.
    { rewrite ty_vvalid_unsized in Hvtable; [|apply syn_sized_slice]. destruct Hvtable as [_ Hpm].
      apply array_len_of_range. move: Hpm. by rewrite /pm_valid /=. }
    set SL := tail_sized_layout (tstruct_lay L 𝔄l) (syn_mty (arrayₛ n0 𝔅)).
    set xs := tstruct_to_inst x.
    rewrite -{1}(array_to_list_to_array (plast x)) vbytes_grd_slice_array.
    iAssert (bytes_grd G F n (struct_ty SL (tyl h++ +[array_ty n0 ty])) l xs)%I
      with "[Fh Ft]" as "B".
    { iApply (bytes_grd_struct_r G F n SL _ (tyl h++ +[array_ty n0 ty]) with "[Fh Ft] [] [Pd]").
      - rewrite struct_offsets_tail_sized syn_align_array.
        rewrite /xs /tstruct_to_inst /psnoc fields_frz_grd_app; [|by rewrite length_tstruct_offsets].
        iFrame "Fh". by iFrame "Ft".
      - iPureIntro. move: Hv. rewrite /syn_vbsize syn_vmty_tstruct_slice.
        by rewrite /syn_mty syn_meta_tstruct_sized_eq.
      - iExists bs. by rewrite -struct_vpad_at_tstruct_slice. }
    iDestruct "B" as "[_ (%fbs & #B)]". iSplit.
    - iPureIntro. rewrite ty_vvalid_unsized; [|apply syn_unsized_tstruct_slice].
      rewrite /ty_vsize -ty_vmty_eq. split; [done|]. rewrite syn_pmeta_tstruct.
      rewrite ty_vvalid_unsized in Hvtable; [by destruct Hvtable|apply syn_sized_slice].
    - iExists fbs. rewrite -{2}(tstruct_of_to_inst x) vbytes_frz_tstruct_inst.
      by setoid_rewrite bytes_frz_tstruct_sized.
  Qed.

  (** The shared view of a struct with a slice tail, from those of its head fields and of its tail
      and a guard of its padding. *)
  Lemma shr_view_tstruct_r κ {𝔄l 𝔅} `{!Sized 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅)
      (x: ~~(tstructₛ L (𝔄l ++ [sliceₛ 𝔅]))) d g tid l :
    forallb syn_sized 𝔄l → ptr_valid_range l (syn_vbsize x) →
    fields_shr_view κ tyl (tstruct_lay L 𝔄l).(sl_offsets) d g tid l (psepl x) -∗
    shr_view κ (slice_ty ty) (plast x) d g tid (l +ₗ tstruct_toffset L 𝔄l (syn_align 𝔅)) -∗
    (∃ bs, @[κ] &&{↑NllftG; g+1}&&> struct_vpad_at L true (𝔄l ++ [sliceₛ 𝔅]) (syn_pmeta x) l bs) -∗
    shr_view κ (tstruct_ty L (tyl h++ +[slice_ty ty])) x d g tid l.
  Proof.
    iIntros (Hnz Hv) "Fh [Bt St] Pd".
    rewrite (fields_shr_view_split κ tyl); [|done].
    iDestruct "Fh" as "[Bh Sh]". iSplit.
    - by iApply (vbytes_grd_tstruct_r with "Bh Bt Pd").
    - rewrite /= fields_ty_shr_app. iFrame "Sh". by iFrame "St".
  Qed.

  Lemma ltys_shrinb_app u {𝔄lb 𝔄la} (lb: hlist lty 𝔄lb) (la: hlist lty 𝔄la) :
    ltys_shrinb u (lb h++ la) ↔ ltys_shrinb u lb ∧ ltys_shrinb u la.
  Proof. induction lb as [|??? lb IH]; simpl; [naive_solver|]. rewrite IH. naive_solver. Qed.

  Lemma ltys_cfacts_app α {𝔄lb 𝔄la} (lb: hlist lty 𝔄lb) (la: hlist lty 𝔄la) :
    foldr bi_sep True (hcmap (λ _ lt, lty_cfacts α lt) (lb h++ la)) ⊣⊢
      foldr bi_sep True (hcmap (λ _ lt, lty_cfacts α lt) lb) ∗
      foldr bi_sep True (hcmap (λ _ lt, lty_cfacts α lt) la).
  Proof.
    induction lb as [|??? lb IH]; simpl; [iSplit; [iIntros "$"|iIntros "[_ $]"]|].
    by rewrite IH assoc.
  Qed.

  Lemma fields_sval_app {𝔄lb 𝔄la} (rs1: plist (λ 𝔅, prfn 𝔅) 𝔄lb) (rs2: plist (λ 𝔅, prfn 𝔅) 𝔄la) ys1 ys2 :
    fields_sval (papp rs1 rs2) (papp ys1 ys2) ↔ fields_sval rs1 ys1 ∧ fields_sval rs2 ys2.
  Proof.
    induction 𝔄lb as [|𝔄 𝔄lb IH]; [destruct rs1, ys1; simpl; naive_solver|].
    destruct rs1 as [r rs1], ys1 as [y ys1]. simpl. rewrite IH. naive_solver.
  Qed.


  Lemma lty_ushapeb_tstruct {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    lty_sshape lt → lty_ushapeb (GStructLty L true (lb h++ +[lt])) = true.
  Proof.
    intros Hsh. simpl. clear -Hsh. induction lb as [|??? lb IH]; [by apply lty_sshapeb_sshape|].
    destruct lb; [|exact IH]. by apply lty_sshapeb_sshape.
  Qed.

  Lemma lty_rfn_fmeta_tstruct {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) x ζm q :
    lty_sshape lt → prfn_fmeta (lty_rfn (GStructLty L true (lb h++ +[lt])) x ζm q).
  Proof.
    intros Hs π.
    rewrite (lty_rfn_pmeta (GStructLty L true (lb h++ +[lt]))); [|by apply lty_ushapeb_pmok, lty_ushapeb_tstruct].
    rewrite lty_rfn_struct fields_rfn_app fields_rfn_cons syn_pmeta_tstruct sem_pmeta_tstruct.
    change (prfn_den (𝔄:=tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])) (inr ?rs) π) with
      (pmap (λ _ r', prfn_den r' π) rs).
    rewrite plast_pmap.
    change (fields_rfn ζm q +[] (S (0 + length 𝔄lb)) (ptl (psepr x))) with (-[]: plist (λ 𝔅, prfn 𝔅) []).
    rewrite -/(psnoc (fields_rfn ζm q lb 0 (psepl x)) _) plast_psnoc.
    rewrite (lty_rfn_fmeta_sshape lt) // lty_rfn_pmeta //. by apply lty_sshape_pmok.
  Qed.

  Lemma shrin_share_all F α : lazyE ⊆ F →
    ∀ {𝔄l} (lts: hlist lty 𝔄l), HForall (λ _ lt, shrin_share_stmt F α lt) lts.
  Proof. intros HF 𝔄l lts. induction lts; constructor; [by apply shrin_share|done]. Qed.

  (** A struct with a slice tail, shared as a whole at the value [y] with valid metadata: its head
      fields and its tail in parallel, its padding lent to [α] (as the struct case of
      [shrin_share]); the shared view of the struct is that of its head fields and of the slice of
      its tail, aligned by the padding ([shr_view_tstruct_r]). *)
  Lemma tstruct_shrin_share {iv: bool} F α {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    lazyE ⊆ F → forallb syn_sized 𝔄lb → lty_sshape lt → syn_sized 𝔅 →
    ltys_shrinb true lb → lty_shrinb true lt →
    ∀ m y ζm q tπ d g tid l, ptr_valid_range l (syn_vbsize y) → pm_valid (syn_pmeta y) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ lty_cfacts α (GStructLty L true (lb h++ +[lt])) -∗
      £(lty_scnt (GStructLty L true (lb h++ +[lt]))) -∗
      ltype_obown true false false iv (GStructLty L true (lb h++ +[lt])) m
        (lty_pat (GStructLty L true (lb h++ +[lt]))) (lty_rfn (GStructLty L true (lb h++ +[lt])) y ζm q)
        tπ d g tid l ={F}=∗
      |={F}▷=>^m shr_proc F α d
        (([†α] ={lazyB}=∗ ltype_obown true false false iv (GStructLty L true (lb h++ +[lt])) m
            (lty_pat (GStructLty L true (lb h++ +[lt])))
            (lty_rfn (GStructLty L true (lb h++ +[lt])) y ζm q) tπ d g tid l) ∗
          shr_zsview α (lty_fold (GStructLty L true (lb h++ +[lt])))
            (lty_rfn (GStructLty L true (lb h++ +[lt])) y ζm q) tπ d g tid l).
  Proof.
    intros HF Hnz Hsh Hnzt Hsb Hst m y ζm q tπ d g tid l Hv Hpv.
    have ?: ↑Nllft ⊆ F by trans lazyE; [rewrite /lazyE; solve_ndisj|done].
    have ?: ↑NllftG ⊆ F by trans lazyE; [apply lazyE_NllftG|done].
    have ? : Sized 𝔅 by done.
    iIntros "#LFT #PROPH #UNIQ #Hfs £ Own".
    iEval (cbn [lty_scnt]; rewrite hsum_app) in "£".
    iDestruct (lc_split 1 with "£") as "[_ £]". iDestruct (lc_split with "£") as "[£b £t]".
    iEval (cbn [lty_cfacts]; rewrite ltys_cfacts_app) in "Hfs". iDestruct "Hfs" as "[Hfb [Hft _]]".
    rewrite lty_rfn_struct fields_rfn_app.
    iEval (cbn [ltype_obownb lty_pat pat_struct]) in "Own".
    iDestruct "Own" as (tπs bs Htπ) "[Fs Pd]".
    rewrite (hmap_lastb_const (λ _ lt, ltype_obown true false false iv lt m)) hmap_app hcmap_app fields_bnode_app_gen.
    change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice.
    rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap //.
    rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap //.
    iDestruct "Fs" as "[Fh Ft]".
    destruct (drop (length 𝔄lb) tπs) as [|tπt rest] eqn:Hdr; [by iDestruct "Ft" as "[]"|].
    iDestruct "Ft" as "[Ft %Hrest]". cbn [head default fields_rfn hmap phd psepr].
    rewrite syn_align_slice -/(tstruct_toffset L 𝔄lb (syn_align 𝔅)).
    set lt0 := tstruct_toffset L 𝔄lb (syn_align 𝔅).
    have Hlh := length_tstruct_offsets L 𝔄lb.
    have Hush := lty_ushapeb_tstruct L lb lt Hsh.
    have Hpmr := lty_rfn_pmeta (GStructLty L true (lb h++ +[lt])) y ζm q (lty_ushapeb_pmok _ Hush).
    rewrite lty_rfn_struct fields_rfn_app in Hpmr.
    iAssert ⌜thin_ptr_aligned l (syn_align (tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])))⌝%I as %Hal.
    { by iDestruct "Pd" as "[_ $]". }
    have Halt : thin_ptr_aligned (l +ₗ lt0) (syn_align 𝔅).
    { have := thin_ptr_aligned_tstruct_tail L 𝔄lb (sliceₛ 𝔅) l PMThin Hal.
      rewrite /struct_goffset tstruct_goffsets_snoc lookup_app_r; [|by rewrite Hlh].
      by rewrite Hlh Nat.sub_diag /= tail_align_slice syn_align_slice. }
    set n0 := length (plast y).
    have ? : ArrayLen n0.
    { apply array_len_of_range. move: Hpv. by rewrite syn_pmeta_tstruct_slice /pm_valid. }
    set SL := tail_sized_layout (tstruct_lay L 𝔄lb) (syn_mty (arrayₛ n0 𝔅)).
    have Hvs : ptr_valid_range l (struct_size SL (𝔄lb ++ [arrayₛ n0 𝔅])).
    { move: Hv. rewrite /syn_vbsize syn_vmty_tstruct_slice. by rewrite /syn_mty syn_meta_tstruct_sized_eq. }
    have Hb := struct_fields_bounds SL (𝔄lb ++ [arrayₛ n0 𝔅]).
    have Hvtable : ptr_valid_range (l +ₗ lt0) (syn_vbsize (𝔄:=sliceₛ 𝔅) (plast y)).
    { have Hf : struct_fields SL (𝔄lb ++ [arrayₛ n0 𝔅]) !! length 𝔄lb =
        Some (lt0, syn_mty (arrayₛ n0 𝔅)).
      { rewrite /struct_fields lookup_zip_with struct_offsets_tail_sized lookup_app_r; [|by rewrite Hlh].
        rewrite Hlh Nat.sub_diag list_lookup_fmap list_lookup_middle // syn_align_array. done. }
      have Hle : (lt0 + syn_bsize (arrayₛ n0 𝔅) ≤ struct_size SL (𝔄lb ++ [arrayₛ n0 𝔅]))%nat :=
        Forall_lookup_1 _ _ _ _ Hb Hf.
      rewrite syn_bsize_array in Hle. apply (ptr_valid_range_shift _ _ _ _ Hvs). exact Hle. }
    iMod (fields_shrin_share _ _ [] with "LFT PROPH UNIQ [//] Hfb £b Fh") as "Fh";
      [done|by apply shrin_share_all|done|done|done| |].
    { intros k o 𝔅' Ho H𝔅. apply (ptr_valid_range_shift _ _ _ _ Hvs).
      have Hf : struct_fields SL (𝔄lb ++ [arrayₛ n0 𝔅]) !! k = Some (o, syn_mty 𝔅').
      { rewrite /struct_fields lookup_zip_with struct_offsets_tail_sized lookup_app_l;
          [|by eapply lookup_lt_Some]. rewrite Ho /= list_lookup_fmap lookup_app_l;
          [|by eapply lookup_lt_Some]. by rewrite H𝔅. }
      exact (Forall_lookup_1 _ _ _ _ Hb Hf). }
    iEval (rewrite /= Nat.add_0_r) in "£t".
    iMod (shrin_share F α HF _ lt Hst (or_intror Hsh) [] iv m (plast y) ζm (fcode (0 + length 𝔄lb) ++ q)
      tπt d g tid (l +ₗ lt0) with "LFT PROPH UNIQ [//] Hft £t Ft") as "Ft"; [by intros ? [= <-]|done|].
    iMod (llftl_borrow _ α (struct_vpad_at L true (𝔄lb ++ [sliceₛ 𝔅])
      (prfn_pmeta (𝔄:=tstructₛ L (𝔄lb ++ [sliceₛ 𝔅]))
        (inr (fields_rfn ζm q lb 0 (psepl y) -++ fields_rfn ζm q +[lt] (0 + length 𝔄lb) (psepr y))))
      l bs) with "LFT [Pd]") as "[Bor Inh]"; [done|by iFrame|].
    iMod (llftl_bor_guard with "LFT Bor") as "#GP"; [done|].
    iModIntro. iCombine "Fh Ft" as "FF". iApply (step_fupdN_wand with "FF"). iIntros "[Fh Ft]".
    iApply (shr_proc_wand with "[Fh Ft]"); [by iApply (shr_proc_sep with "Fh Ft")|].
    iIntros "[[Ih #Vh] [It #Vtable]] !>". iSplitL "Ih It Inh".
    - iIntros "#†α". iMod ("Ih" with "†α") as "Fh". iMod ("It" with "†α") as "Ft".
      iMod (fupd_mask_mono with "(Inh †α)") as ">Pd"; [apply lazyB_Nllft|]. iModIntro.
      cbn [ltype_obownb lty_pat pat_struct]. iExists tπs, bs. iSplit; [done|]. iFrame "Pd".
      rewrite (hmap_lastb_const (λ _ lt, ltype_obown true false false iv lt m)) hmap_app hcmap_app
        fields_bnode_app_gen.
      change (struct_goffsets L true ?A ?pm) with (tstruct_goffsets L A pm). rewrite tstruct_goffsets_snoc ?tail_align_slice.
      rewrite !take_app_length' ?length_tstruct_offsets ?length_hcmap //.
      rewrite !drop_app_length' ?length_tstruct_offsets ?length_hcmap //.
      rewrite Hdr. cbn [head default fields_rfn hmap phd psepr fields_bnode].
      rewrite syn_align_slice -/(tstruct_toffset L 𝔄lb (syn_align 𝔅)). by iFrame.
    - iDestruct "Vh" as (ys' fbsh Hys' _) "[Vh Zhx]". iDestruct "Vtable" as (yt fbt Hyt _) "[Vtable Zt]".
      iDestruct (fields_frz_xgrd_grd with "Zhx") as "Zh".
      iApply shr_zsview_unsized; [rewrite syn_sized_tstruct; intros ?; by eapply syn_sized_slice|].
      have Hlt : length yt = n0.
      { rewrite (lty_rfn_sshape lt) // in Hyt. apply prfn_sval_slice, Forall2_length in Hyt.
        by rewrite -Hyt length_lty_rfn_sshape. }
      have Hpmy : syn_pmeta (𝔄:=tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])) (psnoc ys' yt) = syn_pmeta y.
      { by rewrite !syn_pmeta_tstruct_slice plast_psnoc Hlt. }
      iExists (psnoc ys' yt). iSplit.
      { iPureIntro. apply prfn_sval_struct. rewrite /psnoc fields_sval_app. split; [done|].
        simpl. by split. }
      destruct (lty_sshape_fold lt Hsh) as [tye Htye].
      cbn [lty_fold]. rewrite hmap_app /= Htye.
      have Hv' : ptr_valid_range l (syn_vbsize (𝔄:=tstructₛ L (𝔄lb ++ [sliceₛ 𝔅])) (psnoc ys' yt)).
      { by rewrite (syn_vbsize_pmeta _ y). }
      have Hvtable' : ptr_valid_range (l +ₗ lt0) (length yt * syn_bsize 𝔅) by rewrite Hlt.
      have ? : ArrayLen (length yt) by rewrite Hlt.
      iSplit.
      + iApply (shr_view_tstruct_r with "[Vh] [Vtable] [GP]"); [done|done|rewrite psepl_psnoc; iExact "Vh"|..].
        * rewrite plast_psnoc. iApply shr_view_slice_of_slice_view; [done..|].
          iApply "Vtable"; iPureIntro; [done|done].
        * iExists bs. rewrite Hpmy -Hpmr. iApply (lguards_weaken_later with "GP"). lia.
      + iApply (vbytes_grd_tstruct_r with "[Zh] [Zt] [GP]"); [done|rewrite psepl_psnoc; iExact "Zh"|..].
        * rewrite plast_psnoc. iApply vbytes_grd_slice_of_elems; [done..|].
          by iApply (node_xgrd_slice_elems with "Zt").
        * iExists bs. by rewrite Hpmy -Hpmr.
  Qed.

  (** Sharing a slice place at a fat position below no shared reference and no resolved unique
      borrow as a whole ([lty_shrok], with sized elements), at the whole
      referent of the innermost unique borrow or on a tail path below the last pointer step
      ([pctx_falign]): it becomes [ShrBlocked lt α]; the shared reference is the fat pointer to
      the hole. *)
  Lemma type_share_vplace_noshr_fcomp {𝔅 𝔄} E L p (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty (sliceₛ 𝔅)) α :
    pctx_falign K → pctx_hnsl K → lty_sshape lt → syn_sized 𝔅 → lty_shrok E L α lt →
    lctx_lft_incl E L α (pctx_blft K) → lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α lt (lty_fold lt) (ShrBlocked lt α) (lty_scnt lt).
  Proof.
    intros Hal Hhn Hsh Hnz [Hs Hok] Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    have Hsz : Sized 𝔅 by done.
    have Hsb : lty_sshapeb lt = true by apply lty_sshapeb_sshape.
    have Hn : lty_ofty lt = false by destruct lt.
    have Hc : lty_is_cpd lt by destruct lt.
    have Ho : lty_openedb lt = false by destruct lt.
    have Hf : lty_fatb lt = false by apply lty_sshapeb_fatb.
    have He : ∀ ℭ, sliceₛ 𝔅 = sliceₛ ℭ → syn_sized ℭ by intros ? [= <-].
    have Hpt := pctx_falign_ptail K Hal.
    destruct (pctx_falign_pos K Hal) as (Hpp & Hpr & Hpk).
    have Hcf := pctx_falign_uvfat K Hal.
    destruct (lty_sshape_fold lt Hsh) as [tye Htye].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ ⧗s £s ⧗p Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    set y := pctx_get K x₀.
    set r := lty_rfn lt y ζm (pctx_vpath K).
    have Hpmr : prfn_pmeta r = syn_pmeta y by apply lty_rfn_pmeta, lty_sshape_pmok.
    have Hns : syn_sized (sliceₛ 𝔅) = false.
    { destruct (syn_sized (sliceₛ 𝔅)) eqn:Ez; [|done]. exfalso. apply (syn_sized_slice 𝔅). by rewrite Ez. }
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [done|done|done|].
    iDestruct (lty_shr_bor_ok_cfacts with "L E") as "#Facts"; [done|].
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + (D + (D + D))) with "£")
      as "[£a [£o [£m £d]]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hal1 & (%Hvf & _ & _) & H & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    rewrite Hcf in Hvf. have ? := Hvf I. subst bkh.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_cmode_le K x₀.
    set mh := pctx_cmode K x₀.
    set lK := pctx_vloc K (lty_size lt) x₀.
    (* The hole is aligned, its metadata is valid, and its addresses are valid. *)
    iAssert ⌜thin_ptr_aligned lK (syn_align 𝔅) ∧ pm_valid (syn_pmeta y)⌝%I as %[HalK Hpv].
    { destruct (pctx_uend K) as [κ|] eqn:Hu.
      - destruct Hal1 as [[=]|[Ha Hv]]. rewrite -Hpmr. iPureIntro. split; [|done].
        by rewrite -(syn_align_slice 𝔅).
      - destruct Hal as [Hu'|Ht]; [done|].
        iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[_ Hv]; [done|done|].
        iDestruct (pctx_vbptrs_ltail_aligned K with "P") as %Ha; [done|done|].
        rewrite syn_align_slice in Ha. by iPureIntro. }
    iDestruct (pctx_falign_vbptrs_valid K with "P") as %HlK; [done|done|].
    (* The node at a byte tree, and its facts. *)
    iEval (rewrite Hcf (ltype_bown_nonleaf _ _ Hf)) in "H".
    iEval (rewrite ltype_obown_split (lty_shrin_otoks true lt (lty_pat lt) (lty_shrin_ushrin _ Hs))) in "H". iDestruct "H" as "[H _]".
    have [_ Hbu] := lty_shrin_bok true lt (lty_shrin_ushrin _ Hs) He.
    have Hbok : lty_uniq_bor_ok UESl lt by apply Hbu.
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_dep_gen true lt _ false false _ mh _ r tπ dh gh tid lK)
      with "H") as "[H %Hd]".
    have Hk : UESl ≠ UNone by discriminate.
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_gen true lt _ UESl false _ mh (lty_pat lt) r tπ dh gh tid lK
      Hk Hbok (lty_rok_rfn _ _ _ _)) with "H") as "[H %Hpin]".
    have Hvw : ptr_valid_range lK (syn_vbsize (prfn_wit r)).
    { rewrite (syn_vbsize_pmeta _ y); [exact HlK|]. by rewrite -/(prfn_pmeta r) Hpmr. }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_cpd_inr _ false lt mh _ r tπ dh gh tid lK Hc Ho)
      with "H") as "[H %Hinr]".
    have Hobs : prfn_mobs r ∗ ltype_obown true false false (pctx_hinv K false) lt mh (lty_pat lt) r tπ dh gh tid lK ⊢
      ▷^mh ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.
    { iIntros "[Mo N]". iApply (ltype_bown_obs_gen with "Mo N"); [done|done|apply lty_rok_rfn]. }
    iDestruct (bi.persistent_entails_r _ _ Hobs with "[$H]") as "[[_ H] Obs]".
    { destruct r as [|es] eqn:Er; [done|]. iApply prfn_mobs_slice. }
    iDestruct (lc_weaken mh with "£o") as "£o"; [lia|].
    iMod (lc_fupd_elim_laterN with "£o Obs") as ">#Obs".
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size lt) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by intros _|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Share the contents of the hole. *)
    iAssert (bk_wf []) as "#W0"; [done|].
    iMod (shrin_share _ α with "LFT PROPH UNIQ W0 Facts £s H") as "Upd";
      [solve_ndisj|by apply lty_shrin_ushrin|by right|done|done|].
    iDestruct (lc_weaken mh with "£m") as "£m"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£m Upd") as "Upd".
    iMod ("Upd" with "[%] Hα H2") as "Upd"; [apply _|].
    iDestruct (lc_weaken dh with "£d") as "£d"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">(H2 & Inh & #V)".
    iDestruct "V" as (y' fbs Hy' _) "[#V #Z]".
    have ? := lty_rfn_sval_exact lt Hs (or_intror Hsh) He _ _ _ _ Hy'. subst y'.
    have ? : ArrayLen (length y).
    { apply array_len_of_range. move: Hpv. by rewrite /pm_valid /=. }
    have Hvy : ptr_valid_range lK (length y * syn_bsize 𝔅) by done.
    iAssert (shr_view α (lty_fold lt) y dh gh tid lK ∗
      vbytes_grd (llft_alive α) (↑NllftG) 1 (lty_fold lt) lK y)%I as "#[VS ZS]".
    { rewrite Htye. iSplit.
      - iApply shr_view_slice_of_slice_view; [done..|]. iApply "V"; iPureIntro; [done|done].
      - iApply vbytes_grd_slice_of_elems; [done..|]. by iApply (node_xgrd_slice_elems with "Z"). }
    iAssert (ltype_obown false false true (pctx_hinv K false) (ShrBlocked lt α) mh (lty_pat (ShrBlocked lt α)) r tπ dh gh tid lK)
      with "[Inh]" as "Own".
    { rewrite /= Hn (lty_sshapeb_ushapeb lt Hsb) /=.
      iSplit; [iFrame "Obs"; iPureIntro; split_and!; try done; [by right|intros _; by apply lty_rfn_fmeta_sshape]|].
      iSplit.
      - iApply shr_zsview_unsized; [intros ?; by eapply syn_sized_slice|]. iExists y. by iFrame "VS ZS".
      - iIntros "#†". iMod ("Inh" with "†") as "H". iModIntro. iExists dh, gh. by iFrame. }
    rewrite Hcf.
    iMod ("Cl" $! (ShrBlocked lt α) r dh gh D tπ
      with "[%] [%] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P [Own]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [done|]. apply lty_wfg_shrblk_intro_fat; [|done|done|done|done|done|].
      - by apply lty_shrin_ushrin.
      - by apply lty_wf_plug. }
    { done. }
    { by intros. }
    { rewrite /= Hn. apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { iRight. rewrite /pat_mix. iApply big_sepL_intro. iIntros "!>" (i β Hi).
      destruct i as [|i]; simpl in Hi; [injection Hi as <-|].
      - iRight. iApply big_sepL_intro. iIntros "!>" (j κ Hj). iApply (llftl_incl_trans with "Inclα").
        iApply pctx_blft_incl; [apply pctx_no_shr_holds|by eapply elem_of_list_lookup_2].
      - iLeft. iPureIntro. split; [by eapply elem_of_list_lookup_2|]. simpl. set_solver. }
    { done. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      have Hv: ty_vvalid (lty_fold lt) lK y.
      { apply ty_vvalid_intro_vbsize; [done|done|done]. }
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. exact (ptr_val_vvalid (lty_fold lt) lK y Hv). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iEval (rewrite vptr_ok_slice); by iPureIntro|].
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|done]. }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗1]").
    { eapply lty_wf_plug_change; [done| |done]. apply lty_wfg_shrblk_intro_fat; [|done|done|done|done|done|].
      - by apply lty_shrin_ushrin.
      - by apply lty_wf_plug. }
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗1]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug.
      cbn [lty_num_receipts]. destruct (pctx_vne K); simpl; lia. }
    done.
  Qed.

  Lemma ltys_tshrin_app {𝔄lb 𝔅} (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    ltys_tshrin (lb h++ +[lt]) → forallb syn_sized 𝔄lb ∧ lty_sshape lt ∧ syn_sized 𝔅.
  Proof.
    induction lb as [|𝔄 𝔄lb lt0 lb IH]; [intros [??]; by split_and!|].
    intros H. simpl in H. rewrite hnilb_app_cons in H. destruct H as [Hz Ht].
    destruct (IH Ht) as (? & ? & ?). split_and!; [by apply andb_True|done|done].
  Qed.

  Lemma ltys_shrinb_ushrin {𝔄l} (lts: hlist lty 𝔄l) : ltys_shrinb false lts → ltys_shrinb true lts.
  Proof. induction lts; simpl; [done|]. intros [??]. split; [by apply lty_shrin_ushrin|auto]. Qed.

  Lemma lty_uniq_bor_ok_sshape_utail {𝔄} (lt: lty 𝔄) :
    lty_esized lt → lty_sshape lt → lty_uniq_bor_ok UESl lt → lty_uniq_bor_ok UTail lt.
  Proof. destruct lt; simpl; try done; intros He _ [Hn H]; split; simpl in *; try done; by split. Qed.

  (** A struct with a slice tail, exactly shareable, is byte-observable at the root of a
      region. *)
  Lemma lty_uniq_bor_ok_tstruct u {𝔄lb 𝔅} L (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
    forallb syn_sized 𝔄lb → lty_sshape lt → syn_sized 𝔅 → ltys_shrinb u lb → lty_shrinb u lt →
    lty_uniq_bor_ok URoot (GStructLty L true (lb h++ +[lt])).
  Proof.
    intros Hnz Hsh Hnzt Hsb Hst. apply lty_uniq_bor_ok_struct. split; [simpl; by destruct lb|].
    induction lb as [|𝔄 𝔄lb lt0 lb IH]; simpl.
    - split; [|done]. apply lty_uniq_bor_ok_sshape_utail; [done|done|].
      apply (lty_shrin_bok u lt Hst); [by intros ? [= <-]|done].
    - move: Hnz => /andb_True [Hz1 Hz2]. destruct Hsb as [Hs1 Hs2]. split; [|by apply IH].
      rewrite hnilb_app_cons /=. have Hz := Hz1.
      apply (lty_shrin_bok u lt0 Hs1); [|done]. intros ? ->. by apply syn_sized_slice in Hz.
  Qed.

  (** Sharing a struct with a slice tail at a fat position below no shared reference and no
      resolved unique borrow as a whole ([lty_shrok]: sized head fields and tail elements), at
      the whole referent of the innermost unique borrow or on a tail path
      below the last pointer step ([pctx_falign]): it becomes [ShrBlocked lt α]; the shared
      reference is the fat pointer to the hole. *)
  Lemma type_share_vplace_noshr_tcomp {𝔄lb 𝔅 𝔄} E L p SL
      (K: pctx (tstructₛ SL (𝔄lb ++ [sliceₛ 𝔅])) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) α :
    pctx_falign K → pctx_hnsl K → lty_shrok E L α (GStructLty SL true (lb h++ +[lt])) →
    lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ α) →
    share_wp E L p K α (GStructLty SL true (lb h++ +[lt]))
      (lty_fold (GStructLty SL true (lb h++ +[lt]))) (ShrBlocked (GStructLty SL true (lb h++ +[lt])) α)
      (lty_scnt (GStructLty SL true (lb h++ +[lt]))).
  Proof.
    intros Hal Hhn [Hs Hok] Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    have Hs' := Hs. apply lty_shrin_struct in Hs' as [Ht Hsf].
    apply ltys_shrinb_app in Hsf as [Hsb [Hst _]]. destruct (ltys_tshrin_app lb lt Ht) as (Hnz & Hsh & Hnzt).
    have Hsz : Sized 𝔅 by done.
    have Hush := lty_ushapeb_tstruct SL lb lt Hsh.
    set ls := GStructLty SL true (lb h++ +[lt]).
    have Hn : lty_ofty ls = false by done.
    have Hc : lty_is_cpd ls by done.
    have Ho : lty_openedb ls = false by done.
    have Hf : lty_fatb ls = false by apply lty_ushapeb_fatb.
    have He : ∀ ℭ, tstructₛ SL (𝔄lb ++ [sliceₛ 𝔅]) = sliceₛ ℭ → syn_sized ℭ by intros ? [=].
    have Hpt := pctx_falign_ptail K Hal.
    destruct (pctx_falign_pos K Hal) as (Hpp & Hpr & Hpk).
    have Hcf := pctx_falign_uvfat K Hal.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ ⧗s £s ⧗p Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    set y := pctx_get K x₀.
    set r := lty_rfn ls y ζm (pctx_vpath K).
    have Hpmr : prfn_pmeta r = syn_pmeta y by apply lty_rfn_pmeta, lty_ushapeb_pmok.
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [done|done|done|].
    iDestruct (lty_shr_bor_ok_cfacts with "L E") as "#Facts"; [done|].
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iDestruct (cumulative_time_receipt_sep 1 (S D) with "⧗") as "[⧗c ⧗1]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ £]";
      [solve_ndisj|].
    iDestruct (cumulative_time_receipt_mono 1 with "⧗1") as "⧗1"; [lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K ⊓ α])%I as "#Hua".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_glb; [|iApply llftl_intersect_incl_r].
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Hua"). iApply llftl_intersect_incl_r. }
    iDestruct (lc_weaken ((pctx_vacc_cred K D + 1) + (D + (D + D))) with "£")
      as "[£a [£o [£m £d]]]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd_fat K ls with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hal1 & (%Hvf & _ & _) & H & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    rewrite Hcf in Hvf. have ? := Hvf I. subst bkh.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_cmode_le K x₀.
    set mh := pctx_cmode K x₀.
    set lK := pctx_vloc K (lty_size ls) x₀.
    (* The metadata of the hole is valid, and its addresses are valid. *)
    iAssert ⌜pm_valid (syn_pmeta y)⌝%I as %Hpv.
    { destruct (pctx_uend K) as [κ|] eqn:Hu.
      - destruct Hal1 as [[=]|[_ Hv]]. rewrite -Hpmr. by iPureIntro.
      - destruct Hal as [Hu'|Ht']; [done|].
        by iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[_ Hv]. }
    iDestruct (pctx_falign_vbptrs_valid K with "P") as %HlK; [done|done|].
    iDestruct (pctx_vbptrs_falign_vptr K with "P") as "#Vpk"; [done|].
    (* The node at a byte tree, and its facts. *)
    iEval (rewrite Hcf (ltype_bown_nonleaf _ _ Hf)) in "H".
    iEval (rewrite ltype_obown_split (lty_shrin_otoks true ls (lty_pat ls) (lty_shrin_ushrin _ Hs))) in "H". iDestruct "H" as "[H _]".
    have Hbok : lty_uniq_bor_ok URoot ls.
    { apply (lty_uniq_bor_ok_tstruct false); [done|done|done|exact Hsb|exact Hst]. }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_dep_gen true ls _ false false _ mh _ r tπ dh gh tid lK)
      with "H") as "[H %Hd]".
    have Hk : URoot ≠ UNone by discriminate.
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_pin_gen true ls _ URoot false _ mh (lty_pat ls) r tπ dh gh tid lK
      Hk Hbok (lty_rok_rfn _ _ _ _)) with "H") as "[H %Hpin]".
    have Hvw : ptr_valid_range lK (syn_vbsize (prfn_wit r)).
    { rewrite (syn_vbsize_pmeta _ y); [exact HlK|]. by rewrite -/(prfn_pmeta r) Hpmr. }
    iDestruct (bi.persistent_entails_r _ _ (ltype_bown_cpd_inr _ false ls mh _ r tπ dh gh tid lK Hc Ho)
      with "H") as "[H %Hinr]".
    have Hobs : prfn_mobs r ∗ ltype_obown true false false (pctx_hinv K false) ls mh (lty_pat ls) r tπ dh gh tid lK ⊢
      ▷^mh ◇ ⟨π, pbrel (prfn_den r π) (bt_bytes (tπ π))⟩.
    { iIntros "[Mo N]". iApply (ltype_bown_obs_gen with "Mo N"); [done|done|apply lty_rok_rfn]. }
    iDestruct (bi.persistent_entails_r _ _ Hobs with "[$H]") as "[[_ H] Obs]".
    { iApply proph_obs_true=> π. by apply lty_rfn_fmeta_tstruct. }
    iDestruct (lc_weaken mh with "£o") as "£o"; [lia|].
    iMod (lc_fupd_elim_laterN with "£o Obs") as ">#Obs".
    (* The pointer to the hole. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size ls) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by intros _|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* Share the contents of the hole. *)
    iMod (tstruct_shrin_share _ α SL lb lt with "LFT PROPH UNIQ Facts £s H") as "Upd";
      first [solve_ndisj|done|exact (ltys_shrinb_ushrin _ Hsb)|exact (lty_shrin_ushrin _ Hst)|idtac].
    iDestruct (lc_weaken mh with "£m") as "£m"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£m Upd") as "Upd".
    iMod ("Upd" with "[%] Hα H2") as "Upd"; [apply _|].
    iDestruct (lc_weaken dh with "£d") as "£d"; [lia|].
    iMod (lc_step_fupdN_elim_later with "£d Upd") as ">(H2 & Inh & #V)".
    iDestruct "V" as (y' fbs Hy' Hfb) "[#VS #ZS]".
    have ? := lty_rfn_sval_exact_tstruct SL _ Hs _ _ _ _ Hy'. subst y'.
    iAssert (ltype_obown false false true (pctx_hinv K false) (ShrBlocked ls α) mh (lty_pat (ShrBlocked ls α)) r tπ dh gh tid lK)
      with "[Inh]" as "Own".
    { rewrite /= ?Hn ?Hush /=.
      iSplit; [iFrame "Obs"; iPureIntro; split_and!; try done; [by right|intros _; by apply lty_rfn_fmeta_tstruct]|].
      iSplit.
      - iExists y, fbs. do 2 (iSplit; [done|]). by iFrame "VS ZS".
      - iIntros "#†". iMod ("Inh" with "†") as "H". iModIntro. iExists dh, gh. by iFrame. }
    rewrite Hcf.
    iMod ("Cl" $! (ShrBlocked ls α) r dh gh D tπ
      with "[%] [%] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P [Own]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [done|]. apply lty_wfg_shrblk_intro_ufat; [|done|done|done|done|done|].
      - by apply lty_shrin_ushrin.
      - by apply lty_wf_plug. }
    { done. }
    { by intros. }
    { exact (lty_rok_rfn ls _ _ _). }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { iRight. rewrite /pat_mix. iApply big_sepL_intro. iIntros "!>" (i β Hi).
      destruct i as [|i]; simpl in Hi; [injection Hi as <-|].
      - iRight. iApply big_sepL_intro. iIntros "!>" (j κ Hj). iApply (llftl_incl_trans with "Inclα").
        iApply pctx_blft_incl; [apply pctx_no_shr_holds|by eapply elem_of_list_lookup_2].
      - iLeft. iPureIntro. split; [by eapply elem_of_list_lookup_2|]. simpl. set_solver. }
    { done. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      have Hv: ty_vvalid (lty_fold ls) lK y.
      { apply ty_vvalid_intro_vbsize; [done|done|done]. }
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. exact (ptr_val_vvalid (lty_fold ls) lK y Hv). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iExact "Vpk"|].
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|done]. }
    iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p ⧗1]").
    { eapply lty_wf_plug_change; [done| |done]. apply lty_wfg_shrblk_intro_ufat; [|done|done|done|done|done|].
      - by apply lty_shrin_ushrin.
      - by apply lty_wf_plug. }
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗1]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug.
      cbn [lty_num_receipts]. destruct (pctx_vne K); simpl; lia. }
    done.
  Qed.

  (** Sharing again a shared-blocked slice place (at [β ⊒ α]) at a fat position below no shared
      reference and no resolved unique borrow, on a tail path below the last pointer step or at
      the whole referent of the innermost unique borrow: from its shared view, at its folded
      type; the shared reference is the fat pointer to the hole; the place does not change. *)
  Lemma type_share_vplace_noshr_shrblk_fcpd {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) β α :
    lty_ofty lt = false → lty_shrin lt → pctx_ptail K false → pctx_uvfat K = true →
    lctx_lft_incl E L α β → lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α (ShrBlocked lt β) (lty_fold lt) (ShrBlocked lt β) 0.
  Proof.
    intros Hn Hs Hpt Hcf Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] p by eapply eval_path_closed.
    have Hh : pctx_hnsl K := pctx_hnsl_of_wf K (ShrBlocked lt β) ltac:(by intros []) Hwf.
    have Hw := lty_wf_plug K _ Hwf. destruct Hw as (_ & _ & _ & (_ & Hzc) & _).
    set y := pctx_get K x₀.
    have [Hz He] : (syn_sized 𝔅 ∨ lty_ushapeb lt = true) ∧ (∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ).
    { destruct (proj1 (Hzc Hn)) as [Hz|(Hsh & _ & He)]; [|by split; [right|]].
      split; [by left|]. intros ? ->. by apply syn_sized_slice in Hz. }
    have Hpm : prfn_pmeta (lty_rfn (ShrBlocked lt β) y ζm (pctx_vpath K)) = syn_pmeta y.
    { destruct Hz as [Hz|Hsh]; [have ? : Sized 𝔅 := Hz; solve_pmeta|].
      cbn [lty_rfn]. by apply lty_rfn_pmeta, lty_ushapeb_pmok. }
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd_fat K (ShrBlocked lt β) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & _ & H & P & #UI & Cl)";
      [by rewrite /= Hn|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin). rewrite Hcf.
    set lK := pctx_vloc K (lty_size (ShrBlocked lt β)) x₀.
    iDestruct (pctx_vbptrs_falign_vptr K with "P") as "#Vpk"; [by apply pctx_uvfat_falign|].
    iEval (rewrite /= Hn /=) in "H". iDestruct "H" as "(#Fa & #V & Inh)".
    iDestruct "V" as (y' fbs Hy' Hfb) "[#V' #Z']".
    have ? := lty_rfn_sval_exact_u lt Hs Hz He _ _ _ _ Hy'. subst y'.
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbb _ K (lty_size (ShrBlocked lt β)) G' x₀ bss p True%I t b with "[G'] P");
        [solve_ndisj|by intros _|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iMod ("Cl" $! (ShrBlocked lt β) (lty_rfn lt y ζm (pctx_vpath K)) dh gh D tπ
      with "[%] [%] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P [Inh]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [done|]. by apply lty_wf_plug. }
    { by rewrite /= Hn. }
    { by intros. }
    { rewrite /= Hn. apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { by iLeft. }
    { rewrite /= Hn /=. iFrame "Fa Inh". iExists y, fbs. do 2 (iSplit; [done|]). by iFrame "V' Z'". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists _. iSplit; [by rewrite eval_path_of_val|].
      iAssert (shr_view α (lty_fold lt) y dh gh tid lK) as "#V0".
      { by iApply (shr_view_lft_mono with "Inclα V'"). }
      iDestruct "V0" as "(GPt & _)". iDestruct (vbytes_grd_valid with "GPt") as %Hv.
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|].
      2: { rewrite -ty_val_eq. exact (ptr_val_vvalid (lty_fold lt) lK y Hv). }
      iFrame "⧖". destruct D as [|D']; [lia|].
      iApply (shr_bor_gho_of_view with "[]"); [iExact "Vpk"|].
      iApply (shr_view_depth_mono _ _ _ dh gh); [lia|lia|].
      by iApply (shr_view_lft_mono with "Inclα V'"). }
    iExists _. iSplit; [done|].
    by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  (** Sharing again a shared-blocked compound place (at [β ⊒ α]) below no shared reference and
      no resolved unique borrow, in [Owned] mode or at the whole referent of a unique borrow
      (its body, [vroot_bacc_cpd]): from its shared view, at its folded type, at the shared value
      that its node keeps ([prfn_sval] of its refinement); the place does not change. *)
  Lemma type_share_vplace_noshr_shrblk_ucpd {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) β α (t b: bool) :
    lty_ofty lt = false → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp_u t b E L p K α (ShrBlocked lt β) (ShrBlocked lt β) 0.
  Proof.
    intros Hn Inclα Alv tid x₀ ζm D v Hp Hwf.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ _ _ ⧗p Own".
    rewrite (syn_pmeta_sized (pctx_get K x₀) sized). have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have ?: Closed [] (pctx_vexpr K p).
    { apply pctx_vexpr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed]. }
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod (share_wp_credits with "TIME ⧗ ⧖") as "[£ #⧖S]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "£a";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_cpd K (ShrBlocked lt β) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & H & P & #UI & Cl)";
      [by rewrite /= Hn|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    set lK := pctx_vloc K (lty_size (ShrBlocked lt β)) x₀.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_aligned K with "P") as %HalK; [exact (pctx_sized_of_wfg K _ _ sized Hwf)|].
    iEval (rewrite /= Hn /=) in "H". iDestruct "H" as "(#Fa & #V & Inh)".
    iDestruct "V" as (y' fbs Hy' Hfb) "[#V' #Z']".
    iApply wp_fupd. iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs_prog _ K (lty_size (ShrBlocked lt β)) G' x₀ bss p True%I t b with "[G'] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iMod ("Cl" $! (ShrBlocked lt β) (lty_rfn lt y ζm (pctx_vpath K)) dh gh D tπ
      with "[%] [%] [//] [//] [%] [//] [%] [//] [%] [%] [//] [] [] ⧖ G' P [Inh]") as "(Own & H1)".
    { apply lty_hok_hole_of_wf; [done|]. by apply lty_wf_plug. }
    { by rewrite /= Hn. }
    { by intros. }
    { rewrite /= Hn. apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by iApply proph_obs_true. }
    { by iLeft. }
    { rewrite /= Hn /=. iFrame "Fa Inh". iExists y', fbs. do 2 (iSplit; [done|]). by iFrame "V' Z'". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iSplit; [done|]. iFrame "L". iSplitR.
    { iExists y'. iSplit; [done|]. iExists _. iSplit; [by rewrite eval_path_of_val|].
      rewrite -(val_own_intro_sep _ _ _ _ _ D); [|done|by eapply syn_val_at_thin_ptr_valid].
      iFrame "⧖". destruct D as [|D']; [lia|].
      iAssert (shr_view α (lty_fold lt) y' dh gh tid lK) as "#V0".
      { by iApply (shr_view_lft_mono with "Inclα V'"). }
      iEval (rewrite shr_view_sized) in "V0". iDestruct "V0" as "(GPt' & Shr')".
      iApply (shr_bor_own_intro with "[] Shr'"); [lia|lia|by rewrite ty_bsize_eq|by rewrite ty_align_eq|].
      iApply (bytes_grd_later_mono with "GPt'"). lia. }
    iExists _. iSplit; [done|].
    by iApply (vplace_own_close with "⧖ ⧗p").
  Qed.

  (** The exact share again ([lty_shrin]: the shared value is the value of the place). *)
  Lemma type_share_vplace_noshr_shrblk_cpd {𝔅 𝔄} `{!Sized 𝔅} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) β α :
    lty_ofty lt = false → lty_shrin lt → lctx_lft_incl E L α β →
    lctx_lft_alive E L (pctx_lft K) →
    share_wp E L p K α (ShrBlocked lt β) (lty_fold lt) (ShrBlocked lt β) 0.
  Proof.
    intros Hn Hs Inclα Alv t b tid x₀ ζm D v Hp Hwf.
    have Hz : syn_sized 𝔅 by rename select (Sized _) into Hz'; exact Hz'.
    have He : ∀ ℭ, 𝔅 = sliceₛ ℭ → syn_sized ℭ by intros ? ->; apply syn_sized_slice in Hz.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L #⧖ ⧗ ⧗s £s ⧗p Own".
    iApply (wp_wand with "[-]").
    { iApply (type_share_vplace_noshr_shrblk_ucpd E L p K lt β α t b Hn Inclα Alv
        with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗s £s ⧗p Own"); done. }
    iIntros (w) "(-> & $ & (%y & %Hy & S) & $)". simpl in Hy.
    iSplitR; [iPureIntro; rewrite (syn_pmeta_sized _ sized); by destruct t, b|].
    by rewrite (lty_rfn_sval_exact lt Hs (or_introl Hz) He _ _ _ _ Hy).
  Qed.


  (** The value of the shared reference to a compound place shared as a whole
      ([type_share_place_comp_instr]), as a relation to the refinement [r] and the value [x] of
      the place: at a thin place, a shared value of the refinement ([prfn_sval]: the value up to
      the depths and indices of the nested unique borrows, which their bodies have, with the
      chunks of the unions refreshed at the current bytes of their fields); at a fat place (a
      slice place, a struct with a slice tail), the value of the place. *)
  Definition shr_comp_val {𝔅} (r: prfn 𝔅) (x y: ~~𝔅) : Prop :=
    match syn_kind 𝔅 with MKThin => prfn_sval r y | _ => y = x end.

  (** The compound places shared as a whole below no shared reference and no resolved unique
      borrow ([type_share_place_comp_instr]), at [α], at the hole of [K]:
      - a sized compound place, also with nested unique borrows whose referents are leaves,
        unfolded boxes and unfolded unions ([lty_ushrin], [lty_shr_bor_ok]);
      - a slice place at a fat position: the whole referent of the innermost unique borrow
        ([&*x] for [x: &mut [T]]) or a hole on a tail path below the last pointer step (the
        pointee of a box at any depth, [&*b] for [b: Box<[T]>]; the slice tail of a struct,
        [&b.data] for [b: Box<S>] with [S { len: usize, data: [T] }]; [pctx_falign]), with parts
        shared earlier;
      - a struct with a slice tail whose tail is a slice place, at such a position ([&*x] for
        [x: &mut S], [&*b] for [b: Box<S>]; sized head fields and tail elements,
        [lty_shrok]). *)
  Inductive lty_scomp (E: elctx) (L: llctx) (α: lft) {𝔄} : ∀ {𝔅}, pctx 𝔅 𝔄 → lty 𝔅 → Prop :=
  | scomp_sized {𝔅} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) (lt: lty 𝔅) :
      lty_leafb lt = false → lty_is_cpd lt → lty_ushrin lt → lty_shr_bor_ok E L α lt →
      lty_scomp E L α K lt
  | scomp_slice {𝔅} (K: pctx (sliceₛ 𝔅) 𝔄) (lt: lty (sliceₛ 𝔅)) :
      pctx_falign K → pctx_hnsl K → lty_sshape lt → syn_sized 𝔅 → lty_shrok E L α lt →
      lty_scomp E L α K lt
  | scomp_tstruct {𝔄lb 𝔅} SL (K: pctx (tstructₛ SL (𝔄lb ++ [sliceₛ 𝔅])) 𝔄)
      (lb: hlist lty 𝔄lb) (lt: lty (sliceₛ 𝔅)) :
      pctx_falign K → pctx_hnsl K → lty_shrok E L α (GStructLty SL true (lb h++ +[lt])) →
      lty_scomp E L α K (GStructLty SL true (lb h++ +[lt])).

  (** Sharing a compound place below no shared reference and no resolved unique borrow as a
      whole ([lty_scomp]; with [lty_shrin] at a sized hole, [type_share_place_instr] gives the
      exact value): it becomes [ShrBlocked lt α]; the program is the pointer to the hole, after
      [lty_scnt lt] steps; the new reference is at a value [shr_comp_val] of the place. *)
  Lemma type_share_place_comp_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) α :
    lty_scomp E L α K lt → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ α) →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (skips (lty_scnt lt) (&ˢ (pctx_vptr K p))%E)
      (λ v, +[v ◁ᵥ &shr{α} (lty_fold lt); p ◁ₗ pctx_plug K (ShrBlocked lt α)])
      (λ post '-[x], λ mask π, ∀ y,
        shr_comp_val (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) (pctx_get K x.1) y →
        post -[(pctx_vloc K (lty_size lt) x.1, y); x] mask π).
  Proof.
    intros Hsc Inclα Alv. destruct Hsc as [𝔅 HS K lt Hlb Hc Hs Hok|𝔅 K lt Hal Hhn Hsh Hnz Hok|
      𝔄lb 𝔅 SL K lb lt Hal Hhn Hok].
    - have Hu := type_share_vplace_noshr_ucomp E L p K lt α false true Hlb Hc Hs Hok Inclα Alv.
      intros tid post mask iκs [x []]. iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T _] Obs".
      destruct x as [x₀ ζm]. iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
      iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)".
      have ?: Closed [] (&ˢ (pctx_vptr K p))%E
        by eapply share_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|done].
      iApply (wp_skips with "TIME ⧖"); [solve_ndisj|].
      iIntros "⧗k £k". rewrite /share.
      iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
      change (pctx_vptr K p) with (pe_eval false true (pctx_place K (PEVal p))).
      wp_bind (pe_eval false true _).
      iApply (wp_wand with "[L ⧗ ⧗k £k ⧗p Own]").
      { iApply (Hu with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗k £k ⧗p Own"); done. }
      iIntros (w) "(-> & L & (%y & %Hy & W) & P)". wp_pure _.
      rewrite (syn_pmeta_sized (pctx_get K x₀) sized).
      iExists -[(pctx_vloc K (lty_size lt) x₀, y); (x₀, ζm)]. iFrame.
      iApply (proph_obs_impl with "Obs"). intros π Hpost. apply Hpost.
      by rewrite /shr_comp_val syn_kind_sized.
    - eapply typed_instr_tr_impl;
        [|apply (type_share_of_wp E L I p K); by apply type_share_vplace_noshr_fcomp].
      intros post [x []] mask π Hp. by apply Hp.
    - eapply typed_instr_tr_impl;
        [|apply (type_share_of_wp E L I p K); by apply type_share_vplace_noshr_tcomp].
      intros post [x []] mask π Hp. apply Hp. by rewrite /shr_comp_val /= fmap_app last_snoc.
  Qed.

  (** The share of a sized hole at a shared value ([share_wp_u]) in an evaluation context [Kc],
      whose program continues with the address of the hole (as [type_share_ctx_instr]). *)
  Lemma type_share_ctx_u_instr {𝔅 𝔄 𝔄l 𝔅l} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} α
      (lt lt': lty 𝔅) k (T: tctx 𝔄l) (Kc: list ectx_item) (t: bool) (T': val → tctx 𝔅l) tr :
    share_wp_u t false E L p K α lt lt' k →
    Closed [] (fill Kc (pe_eval t false (pctx_place K (PEVal p)))) →
    (∀ l pm, pm_kind pm = syn_kind 𝔅 →
      typed_instr E L I (MLitV (ptr_value l pm) ◁ᵥ &shr{α} (lty_fold lt) +:: p ◁ₗ pctx_plug K lt' +:: T)
        (fill Kc (pe_tres t false l PMThin)) T' tr) →
    typed_instr E L I (p ◁ₗ pctx_plug K lt +:: T)
      (skips (S k) (fill Kc (pe_eval t false (pctx_place K (PEVal p))))) T'
      (λ post '(x -:: xl), λ mask π,
        ∀ y, prfn_sval (lty_rfn lt (pctx_get K x.1) x.2 (pctx_vpath K)) y →
          tr post ((pctx_vloc K (lty_size lt) x.1, y) -:: x -:: xl) mask π).
  Proof.
    intros Hs HC Hk tid post mask iκs [x xl].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [T TT] Obs".
    destruct x as [x₀ ζm]. iDestruct "T" as (v Hp) "T". iEval (rewrite vplace_own_open) in "T".
    iDestruct "T" as (Hwf D) "(#⧖ & ⧗p & Own)".
    cbn [skips]. wp_bind Skip.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗".
    wp_let. wp_let. iApply (wp_skips with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗k £k".
    iApply (wp_bind (fill Kc)). iApply (wp_mask_mono _ (⊤ ∖ ↑advN)); [solve_ndisj|].
    iApply (wp_wand with "[L ⧗ ⧗k £k ⧗p Own]").
    { iApply (Hs with "LFT LCNT TIME PROPH UNIQ E L ⧖ ⧗ ⧗k £k ⧗p Own"); done. }
    iIntros (w) "(-> & L & (%y & %Hy & W) & P)".
    iAssert ⟨π, tr post ((pctx_vloc K (lty_size lt) x₀, y) -:: (x₀, ζm) -:: xl) mask π⟩%I
      with "[Obs]" as "Obs".
    { iApply (proph_obs_impl with "Obs"). intros π Hpost. by apply Hpost. }
    iDestruct (Hk (pctx_vloc K (lty_size lt) x₀) (syn_pmeta (pctx_get K x₀)) with
      "LFT LCNT TIME PROPH UNIQ E L I [W P TT] Obs") as "WP"; [apply syn_kind_pmeta| |].
    { iSplitL "W"; [iExact "W"|]. iSplitL "P"; [iExact "P"|]. iExact "TT". }
    done.
  Qed.
End share_comp.

(** * The compound unblock *)

Section cunblk.
  Context `{!typeG Σ}.

  (** [lt'] is [lt] with its parts shared-blocked at [α] unblocked (the other parts do not
      change), through structs, boxes, enums at any variant and the slice nodes ([slty_cunblk]: of the slice place of an
      array, of a slice-typed hole): arrays, concatenations, and uniform slices, whose elements
      have no opened nodes ([lty_colok]). *)
  Inductive lty_cunblk (α: lft) : ∀ 𝔄, lty 𝔄 → lty 𝔄 → Prop :=
  | cunblk_shr {𝔄} (lt: lty 𝔄) : lty_ushrin lt → lty_cunblk α 𝔄 (ShrBlocked lt α) lt
  | cunblk_leaf {𝔄} (lt: lty 𝔄) : lty_leafb lt = true → lty_cunblk α 𝔄 lt lt
  | cunblk_struct {𝔄l} (Ly: struct_layout) (lts lts': hlist lty 𝔄l) :
      ltys_cunblk α 𝔄l lts lts' →
      lty_cunblk α _ (GStructLty Ly false lts) (GStructLty Ly false lts')
  | cunblk_asslice {𝔄} n `{!ArrayLen n} (ty: type 𝔄) (lt lt': lty (sliceₛ 𝔄)) :
      slty_cunblk α _ lt lt' → lty_cunblk α _ (AsSliceLty n ty lt) (AsSliceLty n ty lt')
  | cunblk_own {𝔄} n (lt lt': lty 𝔄) :
      lty_cunblk α 𝔄 lt lt' → lty_cunblk α _ (OwnPtrLty n lt) (OwnPtrLty n lt')
  (* An enum at any variant, whose components' receipts do not depend on the depth (they have
     no unique-blocked leaves): the receipts of the enum are the maximum over its variants. *)
  | cunblk_sumany {𝔄l} (EL: enum_layout) (lts lts': hlist lty 𝔄l) :
      HForall (λ _ lt, ∀ e mm, lty_num_receipts lt (S e) mm = lty_num_receipts lt 1 0) lts →
      ltys_cunblk α 𝔄l lts lts' → lty_cunblk α _ (SumAnyLty EL lts) (SumAnyLty EL lts')
  with ltys_cunblk (α: lft) : ∀ 𝔄l, hlist lty 𝔄l → hlist lty 𝔄l → Prop :=
  | cunblks_nil : ltys_cunblk α [] +[] +[]
  | cunblks_cons {𝔄 𝔄l} (lt lt': lty 𝔄) (lts lts': hlist lty 𝔄l) :
      lty_cunblk α 𝔄 lt lt' → ltys_cunblk α 𝔄l lts lts' →
      ltys_cunblk α (𝔄 :: 𝔄l) (lt +:: lts) (lt' +:: lts')
  with slty_cunblk (α: lft) : ∀ 𝔄, lty 𝔄 → lty 𝔄 → Prop :=
  | scunblk_array {𝔄} n (lt lt': lty 𝔄) :
      lty_cunblk α 𝔄 lt lt' → slty_cunblk α _ (ArrayLty n lt) (ArrayLty n lt')
  | scunblk_concat {𝔄} (l r l' r': lty (sliceₛ 𝔄)) px :
      slty_cunblk α _ l l' → slty_cunblk α _ r r' →
      slty_cunblk α _ (ConcatLty l r px) (ConcatLty l' r' px)
  | scunblk_slice {𝔄} (lt lt': lty 𝔄) :
      lty_colok false lt = true → lty_colok false lt' = true →
      lty_cunblk α 𝔄 lt lt' → slty_cunblk α _ (SliceLty lt) (SliceLty lt').

  Scheme lty_cunblk_mut := Induction for lty_cunblk Sort Prop
  with ltys_cunblk_mut := Induction for ltys_cunblk Sort Prop
  with slty_cunblk_mut := Induction for slty_cunblk Sort Prop.
  Combined Scheme lty_cunblk_comb from lty_cunblk_mut, ltys_cunblk_mut, slty_cunblk_mut.

  Notation lown iv m := (λ 𝔅 (lt: lty 𝔅), ltype_own_gcp false false iv lt (Owned m)).

  Lemma ltys_cunblk_hlookup α {𝔄l} (lts lts': hlist lty 𝔄l) :
    ltys_cunblk α 𝔄l lts lts' → ∀ i, lty_cunblk α _ (lts +!! i) (lts' +!! i).
  Proof. induction 1 as [|𝔄 𝔄l lt lt' lts lts' H _ IH]; intros i; inv_fin i; [done|]. apply IH. Qed.

  Lemma hcmap_eq_hlookup {Y} (f: ∀ 𝔄, lty 𝔄 → Y) {𝔄l} (lts lts': hlist lty 𝔄l) :
    (∀ i, f _ (lts' +!! i) = f _ (lts +!! i)) → hcmap f lts' = hcmap f lts.
  Proof.
    revert lts'. induction lts as [|𝔄 𝔄l lt lts IH]; intros lts'; inv_hlist lts'; [done|].
    intros lt' lts' H. cbn [hcmap]. f_equal; [apply (H 0%fin)|]. apply IH=> i. apply (H (FS i)).
  Qed.

  Local Lemma concat_imap_nil' {A B} (fs: list (A → list B)) (h: nat → A) :
    (∀ f, f ∈ fs → ∀ a, f a = []) → concat (imap (λ j f, f (h j)) fs) = [].
  Proof.
    induction fs as [|f fs IH] in h |- *; [done|]. intros Hf. simpl.
    rewrite (Hf f) /=; [|by left]. apply (IH (λ j, h (S j))). intros f' ? a. apply Hf. by right.
  Qed.

  (** The result of a compound unblock has no opened nodes. *)
  Lemma cunblk_no_open_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → lty_no_open lt') ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      ∀ f, f ∈ hcmap (λ _ lt, lty_otoks lt) lts' → ∀ p, f p = []) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → lty_no_open lt').
  Proof.
    apply lty_cunblk_comb; rewrite /lty_no_open; try done.
    - intros 𝔄 lt Hs p. by eapply lty_shrin_otoks.
    - intros 𝔄 lt Hl p. destruct lt; simpl in Hl; try discriminate; done.
    - intros 𝔄l Ly lts lts' _ IH p. cbn [lty_otoks]. by apply concat_imap_nil'.
    - intros 𝔄 n ? ty lt lt' _ IH p. apply IH.
    - intros 𝔄 n lt lt' _ IH p. apply IH.
    - intros f Hf. by apply elem_of_nil in Hf.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ IHs f [->|Hf]%elem_of_cons p; [apply IH|by apply IHs].
    - intros 𝔄 n lt lt' _ IH p. cbn [lty_otoks].
      apply concat_nil_Forall, Forall_fmap, Forall_forall=> j _ /=. apply IH.
    - intros 𝔄 l r l' r' px _ IH1 _ IH2 p. by rewrite /= IH1 IH2.
  Qed.

  Lemma lty_cunblk_no_open α {𝔄} (lt lt': lty 𝔄) : lty_cunblk α 𝔄 lt lt' → lty_no_open lt'.
  Proof. apply cunblk_no_open_gen. Qed.

  Lemma slty_cunblk_rshape α {𝔄} (lt lt': lty 𝔄) :
    slty_cunblk α 𝔄 lt lt' → lty_rshape lt = RSStruct ∧ lty_rshape lt' = RSStruct.
  Proof. by destruct 1. Qed.

  Lemma pat_nth_replicate n p j : j < n → pat_nth (PatStruct (replicate n p)) j = p.
  Proof. intros Hj. by rewrite /pat_nth /= lookup_replicate_2. Qed.

  Notation lbown bk iv m := (λ 𝔅 (lt: lty 𝔅), ltype_obownb bk false false false iv lt m).

  (** The unblock of a shared-blocked node at byte trees, at a backend [bk]: the inheritance gives
      back the contents at the tree of the shared-blocked node. *)
  Lemma unblock_shr_blocked_bown {iv: bool} bk (v: bool) m {𝔄} (lt: lty 𝔄) α r tπ d g tid l :
    lty_otoks lt (lty_pat lt) = [] → (v → bk = []) →
    [†α] -∗ ltype_obownb bk false false v iv (ShrBlocked lt α) m (lty_pat (ShrBlocked lt α)) r tπ d g tid l
      ={lazyE}=∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l.
  Proof.
    intros Ho Hv. destruct (lty_ofty_case lt) as [[ty ->]|Hn].
    { iApply (unblock_shr_blocked_bkind (iv:=iv) bk v m). }
    iIntros "Dead H". rewrite /= Hn /=.
    iDestruct "H" as "([[%Hz _] _] & _ & Inh)".
    iMod (fupd_mask_mono with "(Inh Dead)") as (d' g' [??]) "H"; [apply lazyB_lazyE|].
    iModIntro.
    iAssert (ltype_obownb bk false false false iv lt m (lty_pat lt) r tπ d g tid l) with "[H]" as "H".
    { iApply (ltype_bown_owned_depth_mono _ _ _ _ _ _ _ d' g'); [done|done|].
      rewrite ltype_obown_split Ho. iFrame "H". by rewrite /otoks. }
    destruct Hz as [Hz|Hz].
    - have ? : Sized 𝔄 := Hz. by rewrite ltype_obownb_unfat.
    - apply andb_prop in Hz as [-> Hz]. by rewrite ltype_bown_nonleaf; [|by apply lty_ushapeb_fatb].
  Qed.

  (** The compound unblock at byte trees: the place keeps its byte tree. *)
  Lemma cunblk_bown_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ bk iv (v: bool) m r tπ d g tid l, (v → bk = []) →
      ⊢ [†α] -∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l ={lazyE}=∗
        ltype_obownb bk false false v iv lt' m (lty_pat lt') r tπ d g tid l) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → (∀ bk iv m offsets rs tπs d g tid l,
      ⊢ [†α] -∗ fields_bnode offsets (hmap (lbown bk iv m) lts) (hcmap (λ _ lt, lty_pat lt) lts) rs tπs d g tid l
        ={lazyE}=∗
        fields_bnode offsets (hmap (lbown bk iv m) lts') (hcmap (λ _ lt, lty_pat lt) lts') rs tπs d g tid l) ∧
      ∀ i bk iv (v: bool) m r tπ d g tid l, (v → bk = []) →
        ⊢ [†α] -∗ ltype_obownb bk false false v iv (lts +!! i) m (lty_pat (lts +!! i)) r tπ d g tid l ={lazyE}=∗
          ltype_obownb bk false false v iv (lts' +!! i) m (lty_pat (lts' +!! i)) r tπ d g tid l) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ bk iv v m r tπ d g tid l,
      ⊢ [†α] -∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l ={lazyE}=∗
        ltype_obownb bk false false v iv lt' m (lty_pat lt') r tπ d g tid l).
  Proof.
    apply lty_cunblk_comb.
    - intros 𝔄 lt Hs bk iv v m r tπ d g tid l Hv. iApply unblock_shr_blocked_bown; [|done].
      by eapply lty_shrin_otoks.
    - intros 𝔄 lt _ bk iv v m r tπ d g tid l _. by iIntros "_ $".
    - intros 𝔄l Ly lts lts' _ [IH _] bk iv v m r tπ d g tid l _. iIntros "#†α H".
      destruct r as [|rs]; [done|]. cbn [ltype_obownb lty_pat pat_struct].
      destruct v; cbn [andb]; rewrite !(hmap_lastb_const (λ _ lt, ltype_obownb bk false false false iv lt m));
        iDestruct "H" as (tπs bs Htπ) "[F Pd]"; iMod (IH with "†α F") as "F";
        iModIntro; iExists tπs, bs; by iFrame.
    - intros 𝔄 n ? ty lt lt' _ IH bk iv v m r tπ d g tid l _. iIntros "#†α H".
      destruct r as [|rs]; [done|]. iDestruct "H" as "[H $]".
      by iMod (IH bk iv false with "†α H") as "$".
    - intros 𝔄 n lt lt' _ IH bk iv v m r tπ d g tid l _. iIntros "#†α H".
      destruct r as [|[[l' bs0] r']]; [done|].
      iDestruct "H" as (tπ') "(B & % & Vp & % & Fr & % & % & C)".
      iMod (IH [] false true with "†α C") as "C"; [done|]. iModIntro. iExists tπ'. by iFrame.
    - intros 𝔄l EL lts lts' _ Hcu [_ IH] bk iv v m r tπ d g tid l _. iIntros "#†α H".
      destruct (prfn_enum_cases r) as [[? ->]|(j & r' & ->)].
      { iEval (cbn [ltype_obownb]; rewrite /sum_any_bnodeb) in "H". by iDestruct "H" as "[]". }
      rewrite !ltype_obown_sumany_pinj !pat_nth_sumany.
      iDestruct "H" as (b1 b2 tπ' Htπ) "(R & %Ho & C)".
      iMod (IH j bk true false with "†α C") as "C"; [done|].
      iModIntro. iExists b1, b2, tπ'. iFrame "R C". iSplit; [done|]. iPureIntro.
      apply (lty_cunblk_no_open α _ _ (ltys_cunblk_hlookup α _ _ Hcu j)).
    - split; [|intros i; inv_fin i]. intros bk iv m offsets rs tπs d g tid l. by iIntros "_ $".
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ [IHs IHs']. split; last first.
      { intros i. inv_fin i; [exact IH|]. intros i. exact (IHs' i). }
      intros bk iv m offsets rs tπs d g tid l. iIntros "#†α H".
      destruct offsets as [|o offsets]; [done|]. destruct tπs as [|tπ tπs]; [done|].
      simpl. iDestruct "H" as "[F Fs]".
      iMod (IH bk iv false with "†α F") as "$"; [done|]. by iMod (IHs with "†α Fs") as "$".
    - intros 𝔄 n lt lt' _ IH bk iv v m r tπ d g tid l. iIntros "#†α H".
      destruct r as [|es]; [done|]. cbn [ltype_obownb]. rewrite /array_bnode /elems_bnode.
      iDestruct "H" as "[%Hn (%tπs & %Htπ & H)]". iSplitR; [done|]. iExists tπs. iSplitR; [done|].
      iApply big_sepL2_fupd. iApply (big_sepL2_impl with "H"). iIntros "!>" (j e tπj Hj _) "H".
      have Hj' : j < n by rewrite -Hn; eapply lookup_lt_Some.
      rewrite !pat_nth_replicate //. by iApply (IH bk iv false with "†α H").
    - intros 𝔄 l r l' r' px Hc1 IH1 Hc2 IH2 bk iv v m rr tπ d g tid lc. iIntros "#†α H".
      destruct rr as [|es]; [done|]. cbn [ltype_obownb]. rewrite /concat_bnode.
      destruct (slty_cunblk_rshape _ _ _ Hc1) as [-> ->].
      destruct (slty_cunblk_rshape _ _ _ Hc2) as [-> ->].
      iDestruct "H" as "($ & %tπ1 & %tπ2 & %Htπ & H1 & H2)".
      iMod (IH1 bk iv true with "†α H1") as "H1". iMod (IH2 bk iv true with "†α H2") as "H2".
      iModIntro. iExists tπ1, tπ2. by iFrame.
    - intros 𝔄 lt lt' Hc Hc' _ IH bk iv v m r tπ d g tid l. iIntros "#†α H".
      destruct r as [|es]; [done|]. cbn [ltype_obownb lty_pat]. rewrite /slice_bnode /elems_bnode.
      iDestruct "H" as "(%tπs & %Htπ & H)". iExists tπs. iSplitR; [done|].
      iApply big_sepL2_fupd. iApply (big_sepL2_impl with "H"). iIntros "!>" (j e tπj _ _) "H".
      rewrite /pat_nth /=.
      iDestruct (ltype_obownb_colok_o bk false false false lt with "H") as "H"; [done|].
      iMod (IH bk iv false with "†α H") as "H"; [done|].
      iModIntro. by iApply (ltype_obownb_colok_o bk false false false lt').
  Qed.

  Lemma cunblk_bown {iv: bool} α {𝔄} (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → ∀ bk (v: bool) m r tπ d g tid l, (v → bk = []) →
    [†α] -∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l ={lazyE}=∗
      ltype_obownb bk false false v iv lt' m (lty_pat lt') r tπ d g tid l.
  Proof. intros H bk v m r tπ d g tid l Hv. by iApply (proj1 (cunblk_bown_gen α) _ _ _ H). Qed.

  Lemma cunblk_excl_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ m, slty_excl m lt' = slty_excl m lt) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      hcmap (λ _ lt, lty_excl lt) lts' = hcmap (λ _ lt, lty_excl lt) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ m, slty_excl m lt' = slty_excl m lt).
  Proof.
    apply lty_cunblk_comb; intros; try destruct m; simpl;
      repeat match goal with H : ∀ _, slty_excl _ _ = slty_excl _ _ |- _ => rewrite ?H; clear H end;
      try congruence.
  Qed.
  (** The exclusive bytes at a refinement are kept as well (the refinements are the same,
      [cunblk_rfn_gen]). *)
  Lemma cunblk_vexcl_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ m, slty_vexcl m lt' = slty_vexcl m lt) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      hmap (G:=λ 𝔅, prfn 𝔅 → list nat) (λ _ lt, slty_vexcl None lt) lts' =
        hmap (G:=λ 𝔅, prfn 𝔅 → list nat) (λ _ lt, slty_vexcl None lt) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' →
      (∀ m, slty_vexcl m lt' = slty_vexcl m lt) ∧ lty_rshape lt' = lty_rshape lt).
  Proof.
    apply lty_cunblk_comb.
    - done.
    - done.
    - intros 𝔄l Ly lts lts' Hl IH m. apply functional_extensionality=> r.
      destruct r as [?|rs]; cbn [slty_vexcl].
      + exact (proj1 (cunblk_excl_gen α) _ _ _ (cunblk_struct α Ly lts lts' Hl) m).
      + by rewrite IH.
    - intros 𝔄 n ? ty lt lt' Hs [IH _] m. apply functional_extensionality=> r.
      destruct r as [?|rs]; cbn [slty_vexcl].
      + exact (proj1 (cunblk_excl_gen α) _ _ _ (cunblk_asslice α n ty lt lt' Hs) m).
      + by rewrite IH.
    - done.
    - intros 𝔄l EL lts lts' HF Hl IH m. apply functional_extensionality=> r.
      destruct r as [?|s]; cbn [slty_vexcl].
      + exact (proj1 (cunblk_excl_gen α) _ _ _ (cunblk_sumany α EL lts lts' HF Hl) m).
      + by rewrite IH.
    - done.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ IHs. cbn [hmap]. by rewrite (IH None) IHs.
    - intros 𝔄 n lt lt' Hc IH. split; [|done]. intros m. apply functional_extensionality=> r.
      cbn [slty_vexcl]. by rewrite (IH None) (proj1 (cunblk_excl_gen α) _ _ _ Hc None).
    - intros 𝔄 l r l' r' px _ [IH1 R1] _ [IH2 R2]. split; [|done]. intros m.
      apply functional_extensionality=> rr. cbn [slty_vexcl]. rewrite R1 R2. destruct m; by rewrite !IH1 !IH2.
    - intros 𝔄 lt lt' _ _ Hc IH. split; [|done]. intros m. apply functional_extensionality=> r.
      cbn [slty_vexcl]. destruct m; [|done]. by rewrite (IH None) (proj1 (cunblk_excl_gen α) _ _ _ Hc None).
  Qed.

  Lemma lty_cunblk_vxexcl α {𝔄} (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → ∀ r, lty_vxexcl lt' r = lty_vxexcl lt r.
  Proof.
    intros H r. apply functional_extensionality=> m. rewrite /lty_vxexcl.
    by rewrite (proj1 (cunblk_vexcl_gen α) _ _ _ H m).
  Qed.

  Lemma cunblk_fold_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → lty_fold lt' = lty_fold lt) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      hmap (λ _ lt, lty_fold lt) lts' = hmap (λ _ lt, lty_fold lt) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → lty_fold lt' = lty_fold lt).
  Proof. apply lty_cunblk_comb; intros; simpl; congruence. Qed.

  Lemma lty_cunblk_fold α {𝔄} (lt lt': lty 𝔄) : lty_cunblk α 𝔄 lt lt' → lty_fold lt' = lty_fold lt.
  Proof. apply cunblk_fold_gen. Qed.

  Lemma cunblk_rfn_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      (∀ ζm q j ys, fields_rfn ζm q lts' j ys = fields_rfn ζm q lts j ys) ∧
      hmap (λ _ lt, lty_rfn lt) lts' = hmap (λ _ lt, lty_rfn lt) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q).
  Proof.
    apply lty_cunblk_comb; try done; try (split; [done|done]).
    - intros 𝔄l Ly lts lts' _ [IH _] y ζm q. by rewrite !lty_rfn_struct IH.
    - intros 𝔄 n ? ty lt lt' _ IH y ζm q. by rewrite /= IH.
    - intros 𝔄 n lt lt' _ IH y ζm q. by rewrite /= IH.
    - intros 𝔄l EL lts lts' _ _ [_ IH] y ζm q. cbn [lty_rfn]. by rewrite IH.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ [IHs IHs']. split.
      + intros ζm q j ys. by rewrite !fields_rfn_cons IH IHs.
      + cbn [hmap]. rewrite IHs'. f_equal. fun_ext=> y. fun_ext=> ζm. fun_ext=> q. apply IH.
    - intros 𝔄 n lt lt' _ IH y ζm q. cbn [lty_rfn].
      have -> : (λ j x, lty_rfn lt' x ζm (fcode j ++ q)) = (λ j x, lty_rfn lt x ζm (fcode j ++ q));
        [fun_ext=> j; fun_ext=> x; apply IH|done].
    - intros 𝔄 l r l' r' px _ IH1 _ IH2 y ζm q. by rewrite /= IH1 IH2.
    - intros 𝔄 lt lt' _ _ _ IH y ζm q. cbn [lty_rfn].
      have -> : (λ j x, lty_rfn lt' x ζm (fcode j ++ q)) = (λ j x, lty_rfn lt x ζm (fcode j ++ q));
        [fun_ext=> j; fun_ext=> x; apply IH|done].
  Qed.

  Lemma lty_cunblk_rfn α {𝔄} (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → ∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q.
  Proof. apply cunblk_rfn_gen. Qed.

  (** The receipts of the columns ([lty_ncol], the receipts of the elements of a uniform slice),
      as [cunblk_nrc_gen] and [cunblk_nrc_S_gen] below. *)
  Lemma cunblk_ncol_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ mm, lty_ncol lt' 0 mm = lty_ncol lt 0 mm) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → ∀ mm, hsum (λ _ lt, lty_ncol lt 0 mm) lts' =
        hsum (λ _ lt, lty_ncol lt 0 mm) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ mm, lty_ncol lt' 0 mm = lty_ncol lt 0 mm).
  Proof.
    apply lty_cunblk_comb; intros; simpl;
      repeat match goal with H : ∀ mm: nat, _ = _ |- _ => rewrite H; clear H end; try done.
  Qed.

  Lemma cunblk_ncol_S_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ e mm k,
      lty_ncol lt' (S e) mm + lty_ncol lt 1 k = lty_ncol lt (S e) mm + lty_ncol lt' 1 k) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → ∀ e mm k,
      hsum (λ _ lt, lty_ncol lt (S e) mm) lts' + hsum (λ _ lt, lty_ncol lt 1 k) lts =
        hsum (λ _ lt, lty_ncol lt (S e) mm) lts + hsum (λ _ lt, lty_ncol lt 1 k) lts') ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ e mm k,
      lty_ncol lt' (S e) mm + lty_ncol lt 1 k = lty_ncol lt (S e) mm + lty_ncol lt' 1 k).
  Proof.
    apply lty_cunblk_comb; simpl; try lia.
    - intros 𝔄l Ly lts lts' _ IH e mm k. specialize (IH e mm k). lia.
    - intros 𝔄 n ? ty lt lt' _ IH e mm k. by apply IH.
    - intros 𝔄 n lt lt' _ IH e mm k. by apply IH.
    - intros 𝔄l EL lts lts' _ _ IH e mm k. specialize (IH e mm k). lia.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ IHs e mm k. specialize (IH e mm k). specialize (IHs e mm k). lia.
    - intros 𝔄 n lt lt' _ IH e mm k. specialize (IH e mm k). nia.
    - intros 𝔄 l r l' r' px _ IH1 _ IH2 e mm k. specialize (IH1 e mm k). specialize (IH2 e mm k). lia.
    - intros 𝔄 lt lt' _ _ _ IH e mm k. by apply IH.
  Qed.

  Lemma cunblk_nrc_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ mm, lty_num_receipts lt' 0 mm = lty_num_receipts lt 0 mm) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → (∀ mm, hsum (λ _ lt, lty_num_receipts lt 0 mm) lts' =
        hsum (λ _ lt, lty_num_receipts lt 0 mm) lts) ∧
      ∀ mm, hcmap (λ _ lt, lty_num_receipts lt 0 mm) lts' = hcmap (λ _ lt, lty_num_receipts lt 0 mm) lts) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ mm, lty_num_receipts lt' 0 mm = lty_num_receipts lt 0 mm).
  Proof.
    apply lty_cunblk_comb; intros; repeat match goal with H : _ ∧ _ |- _ => destruct H end;
      try split; intros; simpl;
      repeat match goal with H : ∀ mm: nat, _ = _ |- _ => rewrite H; clear H end; try done.
    (* The uniform slice: the receipts of its column. *)
    match goal with H : lty_cunblk _ _ _ _ |- _ => apply (proj1 (cunblk_ncol_gen α) _ _ _ H) end.
  Qed.

  Lemma lty_cunblk_nrc α {𝔄} (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → ∀ mm, lty_num_receipts lt' 0 mm = lty_num_receipts lt 0 mm.
  Proof. apply cunblk_nrc_gen. Qed.

  Lemma cunblk_wfg_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ s, lty_wfg s lt → lty_wfg s lt') ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → (∀ s, ltys_wfg s false lts → ltys_wfg s false lts') ∧
      ∀ i s, lty_wfg s (lts +!! i) → lty_wfg s (lts' +!! i)) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ s, lty_wfg s lt → lty_wfg s lt').
  Proof.
    apply lty_cunblk_comb.
    - intros 𝔄 lt _ s Hw. destruct (lty_ofty_case lt) as [[ty ->]|Hn].
      + by apply (lty_wfg_leaf _ (ShrBlocked (OfTy ty) α)).
      + by apply (lty_wfg_shrblk_elim _ _ α).
    - done.
    - intros 𝔄l Ly lts lts' Hs [IH _] s. rewrite !lty_wfg_struct.
      intros (Hp & Hr & Hk & Hz & Hrt & Hf). split_and!; [done|done| |done|done|by apply IH].
      move: Hk. destruct (wp_uk s); simpl; try done.
    - intros 𝔄 n ? ty lt lt' Hs IH s. have Hf := proj2 (proj2 (cunblk_fold_gen α)) _ _ _ Hs.
      intros (Hp & Hr & Hk & Hz & Hw). split_and!; [done|done| |done|by apply IH].
      move: Hk. rewrite /lty_wknode /=. destruct (wp_uk s); simpl; by rewrite ?Hf.
    - intros 𝔄 n lt lt' Hs IH s. have Hf := proj1 (cunblk_fold_gen α) _ _ _ Hs.
      intros (Hp & Hr & Hk & Hw). split_and!; [done|done| |by apply IH].
      move: Hk. rewrite /lty_wknode /=. destruct (wp_uk s); simpl; by rewrite ?Hf.
    - intros 𝔄l EL lts lts' _ Hcu [_ IH] s. cbn [lty_wfg]. intros (Hp & Hr & Hk & Hv & Hw).
      split; [exact Hp|]. split; [exact Hr|]. split; [exact Hk|]. split; [done|].
      apply foldr_and_hcmap, HForall_hlookup_iff=> i.
      have Hi := HForall_hlookup _ _ i (proj1 (foldr_and_hcmap _ _) Hw). cbv beta in Hi |- *.
      destruct Hi as (Hsz & Hwi & _). split_and!; [done|by apply IH|].
      apply (lty_cunblk_no_open α _ _ (ltys_cunblk_hlookup α _ _ Hcu i)).
    - split; [done|]. intros i. inv_fin i.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH Hs [IHs IHs']. split; last first.
      { intros i. inv_fin i; [exact IH|]. intros i. exact (IHs' i). }
      intros s [H1 H2]. split; [|by apply IHs].
      have -> : hnilb lts' = hnilb lts by destruct Hs.
      by apply IH.
    - intros 𝔄 n lt lt' _ IH s (Hp & Hr & Hk & Hz & Hw). split_and!; [done|done|done|done|by apply IH].
    - intros 𝔄 l r l' r' px Hl IH1 Hr IH2 s (Hp & Hr' & Hk & Hz & Hw1 & Hw2).
      have Hf1 := proj2 (proj2 (cunblk_fold_gen α)) _ _ _ Hl.
      have Hf2 := proj2 (proj2 (cunblk_fold_gen α)) _ _ _ Hr.
      split_and!; [done|done| |done|by apply IH1|by apply IH2].
      move: Hk. rewrite /lty_wknode /=. destruct (wp_uk s); simpl; by rewrite ?Hf1 ?Hf2.
    - intros 𝔄 lt lt' _ Hc' Hcu IH s (Hp & Hr & Hk & Hz & Hw & _).
      have Hf := proj1 (cunblk_fold_gen α) _ _ _ Hcu.
      split_and!; [done|done| |done|by apply IH|done].
      move: Hk. rewrite /lty_wknode /=. destruct (wp_uk s); simpl; by rewrite ?Hf.
  Qed.

  Lemma lty_cunblk_wfg α {𝔄} (lt lt': lty 𝔄) :
    lty_cunblk α 𝔄 lt lt' → ∀ s, lty_wfg s lt → lty_wfg s lt'.
  Proof. apply cunblk_wfg_gen. Qed.

  Lemma lty_cunblk_nsnode α {𝔄} (lt lt': lty 𝔄) : lty_cunblk α 𝔄 lt lt' → ¬ lty_snode lt.
  Proof. destruct 1 as [|? lt Hl| | | |]; rewrite /lty_snode; try tauto. by destruct lt; try tauto. Qed.

  (** Unblocking a compound place of a place rooted at an owned location after [α]: its
      parts shared-blocked at [α] are given back. *)
  Local Lemma unblock_tctx_oplace_comp {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K}
      (lt lt': lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lty_cunblk α 𝔅 lt lt' → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K lt +:: T) (p ◁ₗown{n} pctx_plug K lt' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Hu Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [[[l bs0] x₀] ζm].
    iDestruct "Own" as (Hwf D d g) "(#⧖0 & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have ? : PctxSwf K by apply (pctx_swf_of_wf_ns (POwn n K) lt (lty_cunblk_nsnode _ _ _ Hu) Hwf).
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †α T") as (dT xl') "[#⧖T ToT']".
    rewrite lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(L1 & Rest & _)"; [by destruct Hvr|].
    iDestruct (bi.persistent_entails_r _ _ (vroot_bframe_hole_bk K _ _ _ _ _ _ _ _ _ _ _ _ _)
      with "Rest") as "[Rest [%Hhf _]]".
    iEval (rewrite -(lty_cunblk_vxexcl _ _ _ Hu)) in "Rest".
    iDestruct (cunblk_bown with "†α L1") as "L1"; [done|done|].
    iMod (fupd_mask_mono with "L1") as "L1"; [rewrite /lazyE; solve_ndisj|].
    iModIntro. iExists dT, ((((l, bs0), x₀), ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(G & T' & #Obs')".
    iModIntro. iFrame "G T'". iSplitR "Obs'".
    { rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
      iSplit; [iPureIntro; eapply (lty_wf_plug_change (POwn n K) lt lt'); [exact Hwf| |];
        [eapply lty_cunblk_wfg; [done|]; by apply (lty_wf_plug (POwn n K) lt Hwf)|
         by apply (lty_cunblk_fold α)]|].
      iExists D, d, g.
      iFrame "⧖0".
      rewrite (_ : lty_num_receipts (pctx_plug K lt') 0 0 = lty_num_receipts (pctx_plug K lt) 0 0);
        last first.
      { rewrite !lty_num_receipts_plug /= pctx_ne_owned (lty_cunblk_nrc _ _ _ Hu). done. }
      iFrame "⧗ Fr Vp". iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
      rewrite lty_rfn_plug (lty_cunblk_rfn _ _ _ Hu).
      iApply (vroot_bown_gplug_close with "L1 [Rest]");
        [rewrite -(lty_cunblk_rfn _ _ _ Hu); apply lty_rfn_lshape|..]. by rewrite Hpm. }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.

  (** A shared-blocked leaf of a place rooted at an owned location is unblocked after [α]. *)
  Lemma unblock_tctx_oplace_shr {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (ty: type 𝔅)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (ShrBlocked (OfTy ty) α) +:: T)
      (p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof. intros. apply unblock_tctx_oplace_comp; [done|by apply cunblk_shr|done]. Qed.

  (** The new pattern has fewer blocked lifetimes, and keeps no lifetime alive by an opened
      node. *)
  Lemma cunblk_blk_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' →
      pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧ pat_okeys (lty_pat lt') = []) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' →
      concat (pat_blk_lfts <$> hcmap (λ _ lt, lty_pat lt) lts') ⊆
        concat (pat_blk_lfts <$> hcmap (λ _ lt, lty_pat lt) lts) ∧
      concat (pat_okeys <$> hcmap (λ _ lt, lty_pat lt) lts') = []) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' →
      pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧ pat_okeys (lty_pat lt') = []).
  Proof.
    apply lty_cunblk_comb.
    - intros 𝔄 lt Hs. split; [simpl; set_solver|by eapply lty_shrin_okeys].
    - intros 𝔄 lt Hl. split; [done|by destruct lt].
    - intros 𝔄l Ly lts lts' _ [IH1 IH2]. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct pat_okeys_struct. split; [|done]. set_solver.
    - intros 𝔄 n ? ty lt lt' _ [IH1 IH2]. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct pat_okeys_struct /= !app_nil_r IH2. done.
    - intros 𝔄 n lt lt' _ [IH1 IH2]. by split.
    - intros 𝔄l EL lts lts' _ _ [IH1 IH2].
      have Hb : ∀ p, pat_blk_lfts (PatSum p) = pat_blk_lfts p by done.
      have Ho : ∀ p, pat_okeys (PatSum p) = pat_okeys p by done.
      change (lty_pat (SumAnyLty EL lts')) with (PatSum (PatStruct (hcmap (λ _ lt, lty_pat lt) lts'))).
      change (lty_pat (SumAnyLty EL lts)) with (PatSum (PatStruct (hcmap (λ _ lt, lty_pat lt) lts))).
      rewrite !Hb Ho !pat_blk_lfts_struct pat_okeys_struct. split; [|done]. set_solver.
    - done.
    - intros 𝔄 𝔄l lt lt' lts lts' _ [IH1 IH2] _ [IHs1 IHs2]. rewrite /= IH2 IHs2.
      split; [set_solver|done].
    - intros 𝔄 n lt lt' _ [IH1 IH2]. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct pat_okeys_struct /= !fmap_replicate IH2. split.
      + induction n as [|n IHn]; simpl; set_solver.
      + induction n as [|n IHn]; [done|]. exact IHn.
    - intros 𝔄 l r l' r' px _ [IH1 IH2] _ [IH3 IH4]. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct pat_okeys_struct /= !app_nil_r IH2 IH4. split; [set_solver|done].
    - intros 𝔄 lt lt' _ _ _ [IH1 IH2]. cbn [lty_pat].
      rewrite !pat_blk_lfts_struct pat_okeys_struct /= !app_nil_r IH2. split; [set_solver|done].
  Qed.

  (** Below a unique borrow, the receipts given back by a compound unblock (one for each part
      shared-blocked at [α] that it gives back) do not depend on the depth. *)
  Lemma cunblk_nrc_S_gen α :
    (∀ 𝔄 lt lt', lty_cunblk α 𝔄 lt lt' → ∀ e mm k,
      lty_num_receipts lt' (S e) mm + lty_num_receipts lt 1 k = lty_num_receipts lt (S e) mm + lty_num_receipts lt' 1 k) ∧
    (∀ 𝔄l lts lts', ltys_cunblk α 𝔄l lts lts' → (∀ e mm k,
      hsum (λ _ lt, lty_num_receipts lt (S e) mm) lts' + hsum (λ _ lt, lty_num_receipts lt 1 k) lts =
        hsum (λ _ lt, lty_num_receipts lt (S e) mm) lts + hsum (λ _ lt, lty_num_receipts lt 1 k) lts') ∧
      ∀ i e mm k, lty_num_receipts (lts' +!! i) (S e) mm + lty_num_receipts (lts +!! i) 1 k =
        lty_num_receipts (lts +!! i) (S e) mm + lty_num_receipts (lts' +!! i) 1 k) ∧
    (∀ 𝔄 lt lt', slty_cunblk α 𝔄 lt lt' → ∀ e mm k,
      lty_num_receipts lt' (S e) mm + lty_num_receipts lt 1 k = lty_num_receipts lt (S e) mm + lty_num_receipts lt' 1 k).
  Proof.
    apply lty_cunblk_comb; simpl; try lia.
    - intros 𝔄l Ly lts lts' _ [IH _] e mm k. specialize (IH e mm k). lia.
    - intros 𝔄 n ? ty lt lt' _ IH e mm k. by apply IH.
    - intros 𝔄 n lt lt' _ IH e mm k. by apply IH.
    - (* The components' receipts do not depend on the depth, before and after. *)
      intros 𝔄l EL lts lts' Hn _ [_ IH] e mm k.
      have Hb : ∀ i, lty_num_receipts (lts +!! i) (S e) mm = lty_num_receipts (lts +!! i) 1 k.
      { intros i. have Hi := HForall_hlookup _ _ i Hn. cbv beta in Hi. by rewrite (Hi e mm) (Hi 0 k). }
      have Ha : ∀ i, lty_num_receipts (lts' +!! i) (S e) mm = lty_num_receipts (lts' +!! i) 1 k.
      { intros i. specialize (IH i e mm k). rewrite (Hb i) in IH. lia. }
      rewrite (hcmap_ext_HForall (λ _ lt, lty_num_receipts lt (S e) mm) (λ _ lt, lty_num_receipts lt 1 k) lts');
        [|by apply HForall_hlookup_iff].
      rewrite (hcmap_ext_HForall (λ _ lt, lty_num_receipts lt (S e) mm) (λ _ lt, lty_num_receipts lt 1 k) lts);
        [|by apply HForall_hlookup_iff].
      lia.
    - split; [lia|]. intros i. inv_fin i.
    - intros 𝔄 𝔄l lt lt' lts lts' _ IH _ [IHs IHs']. split; last first.
      { intros i. inv_fin i; [exact IH|]. intros i. exact (IHs' i). }
      intros e mm k. specialize (IH e mm k). specialize (IHs e mm k). lia.
    - intros 𝔄 n lt lt' _ IH e mm k. specialize (IH e mm k). nia.
    - intros 𝔄 l r l' r' px _ IH1 _ IH2 e mm k. specialize (IH1 e mm k). specialize (IH2 e mm k). lia.
    - intros 𝔄 lt lt' _ _ Hcu _ e mm k. apply (proj1 (cunblk_ncol_S_gen α) _ _ _ Hcu).
  Qed.

  (** The compound unblock of a place ([lty_cunblk]) or of a slice node ([slty_cunblk], at a
      slice-typed hole). *)
  Definition lty_xcunblk α {𝔄} (lt lt': lty 𝔄) : Prop := lty_cunblk α 𝔄 lt lt' ∨ slty_cunblk α 𝔄 lt lt'.

  Lemma slty_cunblk_cpd α {𝔄} (lt lt': lty 𝔄) : slty_cunblk α 𝔄 lt lt' → lty_is_cpd lt ∧ lty_is_cpd lt'.
  Proof. by destruct 1. Qed.

  Lemma xcunblk_fold α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' → lty_fold lt' = lty_fold lt.
  Proof. intros [H|H]; [exact (proj1 (cunblk_fold_gen α) _ _ _ H)|exact (proj2 (proj2 (cunblk_fold_gen α)) _ _ _ H)]. Qed.
  Lemma xcunblk_rfn α {𝔄} (lt lt': lty 𝔄) :
    lty_xcunblk α lt lt' → ∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q.
  Proof. intros [H|H]; [exact (proj1 (cunblk_rfn_gen α) _ _ _ H)|exact (proj2 (proj2 (cunblk_rfn_gen α)) _ _ _ H)]. Qed.
  Lemma xcunblk_wfg α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' → ∀ s, lty_wfg s lt → lty_wfg s lt'.
  Proof. intros [H|H]; [exact (proj1 (cunblk_wfg_gen α) _ _ _ H)|exact (proj2 (proj2 (cunblk_wfg_gen α)) _ _ _ H)]. Qed.
  Lemma xcunblk_vexcl α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' → ∀ m r, slty_vexcl m lt' r = slty_vexcl m lt r.
  Proof.
    intros [H|H] m r; [by rewrite (proj1 (cunblk_vexcl_gen α) _ _ _ H m)|].
    by rewrite (proj1 (proj2 (proj2 (cunblk_vexcl_gen α)) _ _ _ H) m).
  Qed.
  Lemma xcunblk_vxexcl α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' → ∀ r, lty_vxexcl lt' r = lty_vxexcl lt r.
  Proof. intros H r. apply functional_extensionality=> m. apply (xcunblk_vexcl α _ _ H). Qed.
  Lemma xcunblk_nrc_S α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' → ∀ e mm k,
    lty_num_receipts lt' (S e) mm + lty_num_receipts lt 1 k = lty_num_receipts lt (S e) mm + lty_num_receipts lt' 1 k.
  Proof. intros [H|H]; [exact (proj1 (cunblk_nrc_S_gen α) _ _ _ H)|exact (proj2 (proj2 (cunblk_nrc_S_gen α)) _ _ _ H)]. Qed.
  Lemma xcunblk_blk α {𝔄} (lt lt': lty 𝔄) : lty_xcunblk α lt lt' →
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) ∧ pat_okeys (lty_pat lt') = [].
  Proof. intros [H|H]; [exact (proj1 (cunblk_blk_gen α) _ _ _ H)|exact (proj2 (proj2 (cunblk_blk_gen α)) _ _ _ H)]. Qed.
  Lemma xcunblk_bown {iv: bool} α {𝔄} (lt lt': lty 𝔄) :
    lty_xcunblk α lt lt' → ∀ bk (v: bool) m r tπ d g tid l, (v → bk = []) →
    [†α] -∗ ltype_obownb bk false false v iv lt m (lty_pat lt) r tπ d g tid l ={lazyE}=∗
      ltype_obownb bk false false v iv lt' m (lty_pat lt') r tπ d g tid l.
  Proof.
    intros [H|H] bk v m r tπ d g tid l Hv; [by iApply (proj1 (cunblk_bown_gen α) _ _ _ H)|].
    by iApply (proj2 (proj2 (cunblk_bown_gen α)) _ _ _ H).
  Qed.

  (** Unblocking a compound place below a unique borrow (strictly inside its referent, in
      [Owned] mode, or the whole referent, in [Uniq] mode: [vroot_bacc_cpd]) after [α]: its
      parts shared-blocked at [α] are given back at once ([lty_cunblk], or [slty_cunblk] at a
      slice-typed hole); at least one of them is ([lty_num_receipts]: its receipt pays for the
      access). *)
  Local Lemma unblock_tctx_vplace_comp_deep {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    syn_sized 𝔅 ∨ pctx_hnsl K →
    pctx_ulfts K ≠ [] → lty_is_cpd lt ∧ lty_is_cpd lt' → lty_xcunblk α lt lt' →
    lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 →
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K lt +:: T) (p ◁ₗ pctx_plug K lt' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Hsu Hne Hlb Hcu Hlt Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hfold := xcunblk_fold _ _ _ Hcu. have Hrfn := xcunblk_rfn _ _ _ Hcu.
    destruct Hlb as [Hc Hc'].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hwf' : lty_wf (pctx_plug K lt').
    { eapply lty_wf_plug_change; [exact Hwf| |done].
      eapply xcunblk_wfg; [done|]. exact (lty_wf_plug K lt Hwf). }
    (* The receipt of a leaf or padding given back pays for the access. *)
    have Hn : lty_vnrc (pctx_plug K lt) =
      lty_vnrc (pctx_plug K lt') + (lty_num_receipts lt 1 0 - lty_num_receipts lt' 1 0).
    { rewrite !lty_vnrc_plug. destruct (pctx_vne K) as [|ne] eqn:Hne'.
      - exfalso. by apply Hne, pctx_vne_ulfts.
      - have := xcunblk_nrc_S α _ _ Hcu ne (pctx_vnmm K) 0. lia. }
    rewrite Hn. iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    iDestruct (cumulative_time_receipt_mono 1 with "⧗") as "⧗"; [lia|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖0") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "£";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "GhT Lα"). }
    have Hh : pctx_hnsl K.
    { destruct Hsu as [Hz|Hh]; [have ? : Sized 𝔅 := Hz; apply pctx_hnsl_sized|done]. }
    have Hpm : prfn_pmeta (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) = syn_pmeta (pctx_get K x₀).
    { destruct Hsu as [Hz|_]; [solve_pmeta|by apply lty_rfn_pmeta, (lty_pmok_of_wf K lt Hwf)]. }
    iMod (vroot_bacc_cpd_fat K lt with "LFT PROPH UNIQ Hu GP £ Own")
      as (G' dh gh tπ bkh bss) "(% & G' & #G'G & -> & %Hdh & _ & (%Hvf & _ & _) & Hb & P & #UI & Cl)";
      [done|done|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (xcunblk_bown α lt lt' Hcu bkh (pctx_uvfat K) with "†α Hb") as "Hb"; [done|].
    iMod (fupd_mask_mono with "Hb") as "Hb"; [rewrite /lazyE; solve_ndisj|].
    iMod ("Cl" $! lt' (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D tπ
      with "[%] [//] [//] [//] [%] [//] [%] [%] [%] [%] [%] [] [] ⧖0 G' P Hb") as "(Own & GP)".
    { apply lty_hok_hole_of_wf; [apply _|]. by apply lty_wf_plug. }
    { by intros. }
    { rewrite -Hrfn. apply lty_rok_rfn. }
    { rewrite -Hrfn. apply lty_rfn_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { intros _. apply (xcunblk_vexcl α _ _ Hcu). }
    { by iApply proph_obs_true. }
    { iLeft. iPureIntro. destruct (xcunblk_blk α _ _ Hcu) as [Hb1 ->].
      split; [done|set_solver]. }
    iModIntro. iExists dT, ((x₀, ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "T'". iSplitR "Obs'".
    { iExists _. iSplit; [done|]. rewrite -Hrfn. by iApply (vplace_own_close with "⧖0 ⧗r"). }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.

  (** The compound unblock at any position below no shared reference: on an owned path
      ([unblock_tctx_oplace_comp]), or below a unique borrow, with the conditions of
      [unblock_tctx_vplace_comp_deep]. *)
  Lemma unblock_tctx_vplace_comp {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lty_cunblk α 𝔅 lt lt' →
    pctx_owned K ∨ (pctx_ulfts K ≠ [] ∧ (syn_sized 𝔅 ∨ pctx_hnsl K) ∧ (lty_is_cpd lt ∧ lty_is_cpd lt') ∧
      lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 ∧ lctx_lft_alive E L (pctx_lft K)) →
    unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K lt +:: T) (p ◁ₗ pctx_plug K lt' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    intros Hcu [Ho|(Hne & Hs & Hc & Hlt & Alv)] Un;
      [|exact (unblock_tctx_vplace_comp_deep p α K lt lt' T T' E L f Hs Hne Hc (or_introl Hcu) Hlt Alv Un)].
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅' 𝔄' ? n K0| | | | | | | | | | | |]; try done; try (exfalso; exact HR).
    have ? : PctxOwnedPath K0 := Ho. by apply (unblock_tctx_oplace_comp p n α K0).
  Qed.

  (** The compound unblock at a slice-typed hole below a unique borrow (e.g. the whole referent
      of [&mut [T]]) after [α]: the parts shared-blocked at [α] of its slice nodes
      ([slty_cunblk]: a uniform slice whose column is shared, its split parts, arrays) are given
      back at once; at least one of them is. *)
  Lemma unblock_tctx_vplace_slice_comp {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx (sliceₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt lt': lty (sliceₛ 𝔅)) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    slty_cunblk α _ lt lt' → pctx_ulfts K ≠ [] → pctx_hnsl K →
    lty_num_receipts lt' 1 0 < lty_num_receipts lt 1 0 → lctx_lft_alive E L (pctx_lft K) →
    unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K lt +:: T) (p ◁ₗ pctx_plug K lt' +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    intros Hcu Hne Hh Hlt Alv Un.
    exact (unblock_tctx_vplace_comp_deep p α K lt lt' T T' E L f (or_intror Hh) Hne
      (slty_cunblk_cpd α _ _ Hcu) (or_intror Hcu) Hlt Alv Un).
  Qed.
  (** Unblocking a shared-blocked compound place in [Owned] mode (in a place rooted at a value,
      below unique borrows or not) after [α]: the inheritance gives back the contents. *)
  Lemma unblock_tctx_vplace_shr_owned {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_uend K = None → lty_ushrin lt → lty_ofty lt = false →
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (ShrBlocked lt α) +:: T)
      (p ◁ₗ pctx_plug K lt +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Hu Hs Hn Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hw := lty_wf_plug K _ Hwf. destruct Hw as (_ & _ & _ & (_ & Hzc) & _).
    have Hpm : prfn_pmeta (lty_rfn (ShrBlocked lt α) (pctx_get K x₀) ζm (pctx_vpath K)) =
      syn_pmeta (pctx_get K x₀).
    { destruct (proj1 (Hzc Hn)) as [Hz|[Hsh _]]; [have ? : Sized 𝔅 := Hz; solve_pmeta|].
      cbn [lty_rfn]. by apply lty_rfn_pmeta, lty_ushapeb_pmok. }
    rewrite (lty_vnrc_plug K (ShrBlocked lt α)) /=.
    rewrite (_: pctx_vnrc K + (shr_num_receipts (pctx_vne K) + lty_num_receipts lt (pctx_vne K) (pctx_vnmm K)) =
      (pctx_vnrc K + lty_num_receipts lt (pctx_vne K) (pctx_vnmm K)) + shr_num_receipts (pctx_vne K)); [|lia].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "GhT Lα"). }
    iAssert (|={⊤}=> £(pctx_vacc_cred K D))%I with "[⧗]" as ">£a".
    { destruct (pctx_vne K) as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iApply lc_zero.
      - rewrite /shr_num_receipts.
        iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
        rewrite /advance_credits. nia. }
    iMod (vroot_bacc_gen K (ShrBlocked lt α) with "LFT PROPH UNIQ Hu GP £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & _) & Hb & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|done|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite /pctx_vbcloser_gen) in "Cl". rewrite (pctx_kind_owned K) //.
    iEval (rewrite /hole_bown) in "Hb". iEval (rewrite /hole_bown) in "Cl".
    iDestruct (unblock_shr_blocked_bown with "†α Hb") as "Hb"; [by eapply lty_shrin_otoks|done|].
    iMod (fupd_mask_mono with "Hb") as "Hb"; [rewrite /lazyE; solve_ndisj|].
    have Hwf' : lty_wf (pctx_plug K lt).
    { eapply lty_wf_plug_change; [exact Hwf| |done].
      apply (lty_wfg_shrblk_elim _ _ α); [done|]. exact (lty_wf_plug K _ Hwf). }
    iMod ("Cl" $! lt (lty_rfn lt (pctx_get K x₀) ζm (pctx_vpath K)) dh gh D [] 1%Qp True%I None tπh
      with "[%] [//] [//] [%] [//] [%] [//] [%] [%] [%] [] [] ⧖0 G' P [] [Hb]") as "(Own & GP & _)".
    { apply lty_hok_hole_of_wf; [done|]. by apply lty_wf_plug. }
    { intros ??. by rewrite app_nil_r. }
    { apply lty_rok_rfn. }
    { lia. }
    { apply hole_ok_same. }
    { by intros _. }
    { by iApply proph_obs_true. }
    { iLeft. iPureIntro. split; [simpl; set_solver|]. by erewrite lty_shrin_okeys. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. done. }
    iModIntro. iExists dT, ((x₀, ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "T'". iSplitR "Obs'".
    { iExists _. iSplit; [done|]. iApply (vplace_own_close with "⧖0 [⧗r]"); [done| |done].
      by rewrite (lty_vnrc_plug K lt). }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.

  (** Unblocking a shared-blocked place below unique borrows after [α] ([design_docs/shrblocked-lty.md]
      §2.5): [ShrBlocked lt α] becomes [lt] at the same refinement; the receipt of the node (below a
      unique borrow) pays for opening the enclosing borrows. At the whole referent of a unique
      borrow, the state of its body goes back from [PatShrBlocked α p] to [p] ([vroot_bacc_cpd]). *)
  Lemma unblock_tctx_vplace_shr_deep {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} (lt: lty 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (ShrBlocked lt α) +:: T)
      (p ◁ₗ pctx_plug K lt +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    destruct (lty_ofty_case lt) as [[ty ->]|Hn]; [by apply unblock_tctx_vplace_shr_deep_ofty|].
    intros Alv Un G tid [x xl] ?.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf) "Own".
    iAssert (tctx_elt_interp tid (p ◁ₗ pctx_plug K (ShrBlocked lt α)) (x₀, ζm)) with "[Own]" as "Own".
    { iExists v. iSplit; [done|]. rewrite vplace_own_open. by iFrame. }
    have Hw := lty_wf_plug K _ Hwf. destruct Hw as (_ & _ & _ & (Hs & Hzc) & _).
    destruct (Hzc Hn) as [Hzs Hc].
    have Alv' : lctx_lft_alive E L (pctx_lft K) by done.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - have Hc' : lty_is_cpd (ShrBlocked lt α) by rewrite /= Hn.
      have Hlem := unblock_tctx_vplace_comp_deep p α K (ShrBlocked lt α) lt T T' E L f
        ltac:(destruct Hzs as [?|_]; [by left|right; exact (pctx_hnsl_of_wf K (ShrBlocked lt α) ltac:(by intros []) Hwf)])
        (pctx_uend_ulfts_ne K κ Hu) (conj Hc' Hc)
        (or_introl (cunblk_shr α _ Hs)) ltac:(simpl; lia) Alv' Un.
      iApply (Hlem G tid ((x₀, ζm) -:: xl) with "LFT LCNT TIME PROPH UNIQ E L G †α [$Own $T]").
    - iApply (unblock_tctx_vplace_shr_owned p α K lt T T' E L f Hu Hs Hn Alv Un G tid ((x₀, ζm) -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L G †α [$Own $T]").
  Qed.
End cunblk.
