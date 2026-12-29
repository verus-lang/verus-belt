(** * Places below shared references, on bytes

  The referent of a shared reference [&shr{κ}] in a place rooted at a value is a context step [PShr κ K] ([lpath.v]): the place type
  [ShrLty lt κ] ([ltype.v]) is the leaf of [&shr{κ} (lty_fold lt)] together with the
  variants of the sums of [lt] at the (unchanging) referent ([lty_vin]). Nothing below a
  shared reference is owned, blocked or written; the referent is only _viewed_, through the
  guards of its bytes and the (persistent, structural) sharing predicates of its folded
  type.

  The places below a shared reference are of two forms:
  - [p ◁ₗ ShrLty (K2[lt]) κ]: the root is the shared reference itself, a value (e.g. a
    function argument [x: &T]); the address of the hole is [pctx_vexpr (PShr κ K2) p];
  - [p ◁ₗ K1[ShrLty (K2[lt]) κ]], with [PctxNoShr K1] and [PctxVRoot K1] (the first
    [PShr] step, below an owned pointer or a unique borrow at the root, e.g.
    [p ◁ₗown{n} …] or [x: &mut &T]); the address of the hole is
    [pctx_vexpr (pctx_app K1 (PShr κ K2)) p], the place below the reference loaded from the
    address of the hole of [K1] ([pctx_vexpr_app]).
  The dereference of the shared reference checks the alignment of its referent ([pe_dok]),
  from the alignment and the vtables of the reference ([vptr_ok]).

  - Phase 1 (only for the second form, [wp_pshr_open_val]): the access of [pctx_acc.v] to
    the [ShrLty] leaf (in [Owned] or [Uniq] mode, below any number of unique borrows), the
    typed load of the pointer of the shared reference from the bytes of the leaf, and a
    copy of its persistent ownership predicate; the access is closed again with the same
    leaf. (The leaf need not be blocked: its ownership is persistent.)
  - Phase 2 (the shared part [K2]): the _shared view_ ([shr_view]: a guard of the bytes and
    the sharing predicate, i.e. the ownership of [&shr] without its later) is pushed through [K2] ([shr_pctx_view]): fields split the guard of
    the bytes ([bytes_own_struct]), a sum at its variant gives the guard of its payload
    ([cbytes_sum]), an owned pointer steps into its pointee, a unique borrow at [κ']
    continues at [κ ⊓ κ'] and a shared reference at [κ'] at [κ'] ([pctx_slft]). The
    pointers on the path are loaded with guarded typed loads of [MPtr]
    ([wp_load_na_guarded_gen]) from the guards of their bytes ([pctx_sguards],
    [wp_pctx_sexpr]), for which all lifetimes on the path must be alive ([pctx_lft']).

  The leaf below [PShr] is read with a guarded typed [Load] of its MiniRust type, so a
  [Copy] value of any size can be read. The credits come from the first program step of the
  address and, for phase 2, from the load of the pointer of the shared reference (or the
  first step of the address, for the first form); no [Skip] is needed.

  Rules (for both forms):
  - (a) [tctx_change_vplace_shr]/[type_change_vplace_shr_instr]: changing the view of the
    referent for one with the same folded type and fewer variant constraints (unfolding
    pairs, boxes, unique borrows and shared references below [PShr]);
    [type_(un)fold_vplace_shr_instr]: [OfTy (&shr{κ} ty)] ↔ [ShrLty (OfTy ty) κ] at the
    hole of [K1];
  - (b) [shr_view_copy]: the ownership of a [Copy] leaf from its shared view (used by the
    read access [wp_vplace_racc] of [place_read.v], for the read rule and the byte copies);
  - (c) a shared reference to a sub-place, at [pctx_slft K2 κ]: [type_share_place_instr] of
    [place_fat.v];
  - (d) [type_case_vplace_pshr]: case analysis on a sum (a guarded typed [Load] of its
    tag), recording the variant in the place type;
  - (e) resolve/drop: a [ShrLty] is a leaf ([lty_rslv_shr]).

  See [design_docs/verus-belt-phase3-design.md], section "PShr", and
  [design_docs/minirust-memory-model.md]. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own shr_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own bytes_layout value_ctx unit freeable_util sum place_shr place_resolve place_puniq place_sum place_deep tstruct_fields pctx_tree bytes_comb.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Shared views *)

Section shr_view.
  Context `{!typeG Σ}.

  (** The shared view [shr_view] is defined in [typing/ltype.v]. *)

  Lemma shr_view_sized {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) y d g tid l :
    shr_view κ ty y d g tid l ⊣⊢
      bytes_shr κ (g+1) ty l y ∗ ty.(ty_shr) κ y d g tid.
  Proof. by rewrite /shr_view vbytes_grd_sized. Qed.

  Lemma shr_view_lft_mono {𝔄} κ κ' (ty: type 𝔄) y d g tid l :
    κ' ⊑ κ -∗ shr_view κ ty y d g tid l -∗ shr_view κ' ty y d g tid l.
  Proof.
    iIntros "#Incl #(Pt & Shr)". iSplit; [by iApply (vbytes_grd_trans_r with "Incl Pt")|].
    by iApply (ty_shr_lft_mono0 with "Incl Shr").
  Qed.

  Lemma shr_sview_lft_mono {𝔄} κ κ' (ty: type 𝔄) r d g tid l :
    κ' ⊑ κ -∗ shr_sview κ ty r d g tid l -∗ shr_sview κ' ty r d g tid l.
  Proof.
    iIntros "#Incl (%y & % & V)". iExists y. iSplit; [done|]. by iApply (shr_view_lft_mono with "Incl V").
  Qed.

  (** The ownership predicate of a shared reference gives the shared view of its
      referent, after [g+1] laters (of any type: sized, or a slice). *)
  Lemma shr_bor_gho_view {𝔄} κ (ty: type 𝔄) (l: thin_ptr) y d g tid :
    (&shr{κ} ty).(ty_gho_own) (l, y) d g tid -∗
      ⌜d ≠ 0%nat⌝ ∗ ▷^(g+1) shr_view κ ty y (pred d) g tid l.
  Proof.
    destruct d as [|d]; [by iIntros "[]"|]. rewrite /=. iIntros "#(_ & _ & Pt & Shr)".
    iSplit; [done|]. iNext. by iFrame "Pt Shr".
  Qed.

  (** And back, with the alignment and the vtables of the referent. *)
  Lemma shr_bor_gho_of_view {𝔄} κ (ty: type 𝔄) (l: thin_ptr) y d g tid :
    vptr_ok l y -∗ shr_view κ ty y d g tid l -∗ (&shr{κ} ty).(ty_gho_own) (l, y) (S d) g tid.
  Proof.
    iIntros "#Vp #(Pt & Shr)". iDestruct (vbytes_grd_valid with "Pt") as %Hv.
    rewrite /=. by iFrame "Vp Pt Shr".
  Qed.

  Lemma enum_shr_pinj {EL 𝔄l} (tyl: typel 𝔄l) i κ x0 d g tid :
    ty_shr (enum_ty EL tyl) κ (pinj i x0) d g tid ⊣⊢ ty_shr (tyl +!! i) κ x0 d g tid.
  Proof. rewrite [ty_shr (enum_ty EL tyl)]/ty_shr /enum_ty /=. by rewrite to_xsum_pinj. Qed.

  (** A guarded load of a pointer of metadata [pm] (a fat pointer for a slice). *)
  Lemma wp_ptr_vload_guarded E (l l': thin_ptr) pm (G: iProp Σ) k (Ψ: val → iProp Σ) :
    ↑NllftG ⊆ E →
    ptr_vgrd G k l l' pm -∗ G -∗ £(2 * k) -∗ (G -∗ Ψ (MLitV (ptr_value l' pm))) -∗
    WP Load Na1Ord (ptr_mty (pm_kind pm)) #l @ E {{ Ψ }}.
  Proof.
    iIntros (?) "(%bs & #Gp) G £ HΨ".
    iApply (wp_load_na_guarded_gen _ _ _ (ptr_value l' pm) G (ptr_vcell_at l l' pm bs)
      (λ bs, ptr_vbytes l' pm bs ∧ thin_ptr_aligned l PTR_ALIGN) k
      with "[$G $£]");
      [done|intros ? [_ ?]; by rewrite mty_align_ptr_mty|intros ? [Hb ?]; exact Hb|
       solve_check_value_triv|..].
    { iSplit; [done|]. iIntros "!> (Hbs & %Hbs & %Hal)". iExists bs. iFrame "Hbs".
      iSplit; [done|]. iIntros "Hbs". by iFrame. }
    iIntros "!> G". by iApply "HΨ".
  Qed.

  (** A type without cells is sized (the slices have cells, [syn_nocell]). *)
  Lemma nocell_sized {𝔄} : NoCell 𝔄 → Sized 𝔄.
  Proof.
    rewrite /NoCell /Sized. intros Hc. destruct (syn_sized 𝔄) eqn:Hs; [done|].
    rewrite syn_nocell_unsized in Hc; [done|]. intros H. by rewrite Hs in H.
  Qed.

  (** The value of a [Copy] type from its sharing predicate, guarded by [G]. *)
  Lemma shr_view_copy {𝔄} κ (ty: type 𝔄) `{!Copy ty} y d g tid l (G: iProp Σ) E :
    ↑NllftG ⊆ E → Timeless G →
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £((g + 1) + (g + 1)) -∗
    shr_view κ ty y d g tid l ={E}=∗
      ∃ w, ⌜ty.(ty_val) y = Some w⌝ ∗ ty.(ty_gho_own) y d g tid ∗ G.
  Proof.
    assert (NoCell 𝔄) by exact (copy_nocell ty). have ? : Sized 𝔄 by apply nocell_sized.
    iIntros (??) "#Gκ G [£g £v] #(Pt & Shr)".
    iDestruct (copy_shr with "Shr") as "#GGho".
    iDestruct (guards_transitive_right with "Gκ GGho") as "#GGho'".
    iAssert (|={E}=> ty.(ty_gho_own) y d g tid ∗ G)%I with "[G £g]" as ">[#Gho G]".
    { leaf_open_laters "GGho'" with "G" as "Gho1"; [solve_ndisj|].
      iMod (lc_fupd_add_laterN with "£g Gho1") as "[#Gho1 Hclose]".
      iMod ("Hclose" with "Gho1") as "$". by iModIntro. }
    iEval (rewrite vbytes_grd_sized) in "Pt".
    iDestruct "Pt" as "[_ [%fbs Pt]]".
    iDestruct (guards_transitive_right with "Gκ Pt") as "#GP".
    iMod (guards_open_later with "GP G") as "Open"; [solve_ndisj|].
    iMod (lc_fupd_elim_laterN with "£v Open") as ">[Pt1 Back]".
    iDestruct (bytes_frz_val with "Pt1") as %[w Hw].
    iMod ("Back" with "Pt1") as "G".
    iModIntro. iExists w. by iFrame "Gho G".
  Qed.
End shr_view.

(** * Shared views of the nodes of a place

The shared view of a node of a place below a shared reference ([node_view]) is the shared
view of its folded type ([shr_view]), but for a slice node: the guard of the bytes of a
slice cannot be split into guards of sub-slices, so the shared view of a slice is that of
its elements ([slice_view], at the stride of the element), for any element type of which
the folded type of the node is the slice (the folded types of the slice places are known
only up to their equations, [pctx_feq]). It is obtained from the shared view of a slice
([node_view_intro]) or of an array, and gives the shared view of an
element of a sized type. *)
Section node_view.
  Context `{!typeG Σ}.

  Definition slice_view {𝔄} (κ: lft) (ty: type 𝔄) (ys: list (~~𝔄)) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    [∗ list] j ↦ y ∈ ys, shr_view κ ty y d g tid (l +ₗ (j * syn_bsize 𝔄)%nat).

  Global Instance slice_view_persistent {𝔄} κ (ty: type 𝔄) ys d g tid l :
    Persistent (slice_view κ ty ys d g tid l) := _.

  Lemma slice_view_take_drop {𝔄} κ (ty: type 𝔄) ys k d g tid l :
    k ≤ length ys →
    slice_view κ ty ys d g tid l ⊣⊢ slice_view κ ty (take k ys) d g tid l ∗
      slice_view κ ty (drop k ys) d g tid (l +ₗ (k * syn_bsize 𝔄)%nat).
  Proof.
    intros Hk. rewrite /slice_view -{1}(take_drop k ys) big_sepL_app length_take_le //.
    by setoid_rewrite shift_thin_ptr_stride.
  Qed.

  (** The guards of the bytes of the elements of an array. *)
  Lemma bytes_grd_array_elems {𝔄} `{!Sized 𝔄} G E k n `{!ArrayLen n} (ty: type 𝔄) l
      (xs: ~~(arrayₛ n 𝔄)) :
    bytes_grd G E k (array_ty n ty) l xs -∗
    [∗ list] j ↦ x ∈ array_to_list xs, bytes_grd G E k ty (l +ₗ (j * syn_bsize 𝔄)%nat) x.
  Proof.
    iIntros "#Pt". iApply big_sepL_intro. iIntros "!>" (j x Hx).
    have Hlt : (j < n)%nat by rewrite -(length_array_to_list xs); eapply lookup_lt_Some.
    iApply (bytes_grd_sub with "Pt").
    - rewrite !ty_bsize_eq syn_bsize_array.
      trans ((j + 1) * syn_bsize 𝔄)%nat; [rewrite Nat.mul_add_distr_r; lia|].
      apply Nat.mul_le_mono_r. lia.
    - intros fv Hfv. rewrite -!ty_fval_eq -syn_fval_array_to_list in Hfv.
      destruct (array_mty_fv_sub (array_to_list xs) j x fv Hx Hfv) as (fvx & ? & ?).
      exists fvx. split; [by rewrite -ty_fval_eq|].
      by rewrite -!ty_mty_eq syn_mty_array -(length_array_to_list xs).
  Qed.

  Lemma slice_view_intro {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) ys d g tid l :
    ([∗ list] j ↦ x ∈ ys, bytes_shr κ (g+1) ty (l +ₗ (j * syn_bsize 𝔄)%nat) x) -∗
    ty_shr (slice_ty ty) κ ys d g tid -∗ slice_view κ ty ys d g tid l.
  Proof.
    iIntros "#Pts #Shr". iEval (rewrite /=) in "Shr".
    iAssert ([∗ list] j ↦ x ∈ ys,
      bytes_shr κ (g+1) ty (l +ₗ (j * syn_bsize 𝔄)%nat) x ∗ ty_shr ty κ x d g tid)%I as "H".
    { rewrite !big_sepL_sep. iFrame "Pts Shr". }
    iApply (big_sepL_impl with "H"). iIntros "!>" (j x _) "#(A & B)".
    rewrite shr_view_sized. by iFrame "A B".
  Qed.

  (** The shared view of a slice (of sized elements) is that of its elements. *)
  Lemma slice_view_of_shr_view {𝔄} `{!Sized 𝔄} κ (ty: type 𝔄) ys d g tid l :
    shr_view κ (slice_ty ty) ys d g tid l -∗ slice_view κ ty ys d g tid l.
  Proof.
    iIntros "#(Pt & Shr)". iDestruct (vbytes_grd_valid with "Pt") as %Hv.
    have ? : ArrayLen (length ys) := slice_ty_vvalid_len _ _ _ Hv.
    iEval (rewrite -{1}(array_to_list_to_array ys) vbytes_grd_slice_array) in "Pt".
    iDestruct (bytes_grd_array_elems with "Pt") as "Pts". rewrite array_to_list_to_array.
    by iApply (slice_view_intro with "Pts Shr").
  Qed.

  (** The shared view of a node of a place, of folded type [T]. *)
  Definition node_view {𝔄} (κ: lft) :
      type 𝔄 → ~~𝔄 → nat → nat → thread_id → thin_ptr → iProp Σ :=
    match 𝔄 as 𝔄' return type 𝔄' → ~~𝔄' → nat → nat → thread_id → thin_ptr → iProp Σ with
    | sliceₛ 𝔄e => λ T ys d g tid l,
        (□ ∀ ty, ⌜T = slice_ty ty⌝ → ⌜syn_sized 𝔄e⌝ → slice_view κ ty ys d g tid l)%I
    | _ => λ T, shr_view κ T
    end.

  Global Instance node_view_persistent {𝔄} κ (T: type 𝔄) y d g tid l :
    Persistent (node_view κ T y d g tid l).
  Proof. destruct 𝔄; apply _. Qed.

  Lemma node_view_sized {𝔄} `{!Sized 𝔄} κ (T: type 𝔄) y d g tid l :
    node_view κ T y d g tid l ⊣⊢ shr_view κ T y d g tid l.
  Proof.
    rename select (Sized _) into Hs. destruct 𝔄; try done. exfalso. by eapply syn_sized_slice.
  Qed.

  (** The shared view of a node at its refinement [r]: at a value of [r] as it is in memory
      ([prfn_sval]). *)
  Definition node_sview {𝔄} (κ: lft) (T: type 𝔄) (r: prfn 𝔄) (d g: nat) (tid: thread_id)
      (l: thin_ptr) : iProp Σ :=
    ∃ y, ⌜prfn_sval r y⌝ ∗ node_view κ T y d g tid l.

  Global Instance node_sview_persistent {𝔄} κ (T: type 𝔄) r d g tid l :
    Persistent (node_sview κ T r d g tid l) := _.

  Lemma node_view_intro {𝔄} κ (T: type 𝔄) y d g tid l :
    shr_view κ T y d g tid l -∗ node_view κ T y d g tid l.
  Proof.
    destruct 𝔄; try (iIntros "$"). iIntros "#V !>" (ty -> Hs).
    have ? : Sized 𝔄 := Hs. by iApply slice_view_of_shr_view.
  Qed.

End node_view.

(** * The variants below a shared reference *)

Section pctx_vin.
  Context `{!typeG Σ}.

  (** The value [y] of the root is of the variants of the sums of the siblings and of the
      path of [K]. *)
  (** The variants of the fields [lts]. *)
  Definition ltys_vin : ∀ {𝔅l}, hlist lty 𝔅l → plist (~~) 𝔅l → Prop :=
    fix go {𝔅l} (lts: hlist lty 𝔅l) : plist (~~) 𝔅l → Prop :=
      match lts with
      | +[] => λ _, True
      | lt +:: lts' => λ xs, lty_vin lt (phd xs) ∧ go lts' (ptl xs)
      end.

  Lemma lty_vin_struct {𝔄l} Lay u (lts: hlist lty 𝔄l) x :
    lty_vin (GStructLty Lay u lts) x = ltys_vin lts x.
  Proof. done. Qed.

  Lemma ltys_vin_app {𝔄lb 𝔄la} (lb: hlist lty 𝔄lb) (la: hlist lty 𝔄la) x :
    ltys_vin (lb h++ la) x ↔ ltys_vin lb (psepl x) ∧ ltys_vin la (psepr x).
  Proof.
    induction lb as [|𝔄 𝔄lb lt lb IH] in x |- *; simpl; [naive_solver|].
    destruct x as [x0 x]. simpl. rewrite IH. naive_solver.
  Qed.

  Lemma ltys_vin_ofty {𝔄l} (tyl: typel 𝔄l) x : ltys_vin (hmap (λ _ ty, OfTy ty) tyl) x.
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. destruct x. by split. Qed.

  (** The variants of an unfolded union: the valid fields are valid entries, at which the value
      is in their place types (the other fields may be valid or not). *)
  Lemma lty_vin_union {𝔄l} UL (tyl: typel 𝔄l) (lts: hlist (λ 𝔅, option (lty 𝔅)) 𝔄l) x :
    lty_vin (UnionLty UL tyl lts) x ↔
      ∀ j lt, lts +!! j = Some lt → ∃ y, x.2 -!! j = Some y ∧ lty_vin lt y.
  Proof.
    destruct x as [rc xs]. cbn [lty_vin snd].
    induction lts as [|𝔅 𝔅l ol lts IH] in xs |- *.
    { split; [intros _ j; inv_fin j|done]. }
    destruct xs as [o xs]. cbn [phd ptl]. rewrite IH. split.
    - intros [Hh Ht] j. inv_fin j.
      + intros lt Hl. simpl in Hl. subst ol. destruct o as [y|]; [by exists y|done].
      + intros j. apply Ht.
    - intros Ht. split.
      + destruct ol as [lt|]; [|by destruct o].
        destruct (Ht 0%fin lt eq_refl) as (y & Hy & Hv). simpl in Hy. by subst o.
      + intros j. apply (Ht (FS j)).
  Qed.

  Fixpoint pctx_vin {𝔅 𝔄} (K: pctx 𝔅 𝔄) : ~~𝔄 → Prop :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → Prop with
    | PHole => λ _, True
    | GPField _ _ lb K la => λ y,
        ltys_vin lb (psepl y) ∧ pctx_vin K (phd (psepr y)) ∧ ltys_vin la (ptl (psepr y))
    | GPOwn _ _ K | PShr _ K => λ y, pctx_vin K y.2
    | PSum _ _ i _ K => λ y, match psum_proj i y with Some z => pctx_vin K z | None => False end
    (* The field of an unfolded union below a shared reference: the valid siblings are valid
       entries, at which the value is in their place types (the other fields may be valid or
       not). *)
    | PUnionF _ _ os i _ K => λ y,
        (∀ j lt, j ≠ i → os +!! j = Some lt → ∃ z, y.2 -!! j = Some z ∧ lty_vin lt z) ∧
        match y.2 -!! i with Some z => pctx_vin K z | None => False end
    | PUniq _ K | PResUniq _ K => λ y, pctx_vin K (uniq_bor_current y)
    | PConcatL K r px => λ ys, px_ok px ∧ px_len px (length ys) ≤ length ys ∧
        pctx_vin K (take (px_len px (length ys)) ys) ∧ lty_vin r (drop (px_len px (length ys)) ys)
    | PConcatR l K px => λ ys, px_ok px ∧ px_len px (length ys) ≤ length ys ∧
        lty_vin l (take (px_len px (length ys)) ys) ∧ pctx_vin K (drop (px_len px (length ys)) ys)
    | PElem w K => λ ys, length ys = 1 ∧ pctx_vin K (hd w ys)
    | PAsSlice _ _ K => λ ys, pctx_vin K (array_to_list ys)
    | @PAsArray _ _ _ 𝔄' k _ _ w K => λ ys, 0 < k ∧ syn_sized 𝔄' ∧ length ys = k ∧
        pctx_vin K (parray_set k w ys)
    (* (No opened node in a view.) *)
    | POpened _ _ _ _ => λ _, False
    | PSliceAt lt px w K => λ ys, px_ok px ∧ px_len px 0 < length ys ∧
        (∀ j x, j ≠ px_len px 0 → ys !! j = Some x → lty_vin lt x) ∧
        pctx_vin K (nth (px_len px 0) ys w)
    end.

  (** No opened node in a view. *)
  Lemma pctx_vin_no_opened {𝔅 𝔄} (K: pctx 𝔅 𝔄) y : pctx_vin K y → pctx_no_opened K.
  Proof.
    induction K in y |- *; cbn [pctx_vin pctx_no_opened]; intros H; try done;
      first [by eapply IHK
            |destruct H as (_ & H & _); by eapply IHK
            |destruct H as (_ & _ & _ & H); by eapply IHK
            |destruct H as (_ & _ & H & _); by eapply IHK
            |destruct H as [_ H]; by eapply IHK
            |destruct (psum_proj _ _); [by eapply IHK|done]
            |destruct H as [_ H]; destruct (_ -!! _); [by eapply IHK|done]].
  Qed.

  (** In a view the value is in the place: setting the hole to its value keeps the value. *)
  Lemma pctx_set_get_vin {𝔅 𝔄} (K: pctx 𝔅 𝔄) y : pctx_vin K y → pctx_set K y (pctx_get K y) = y.
  Proof.
    induction K in y |- *; simpl; intros Hin.
    - done.
    - destruct Hin as (_ & Hin & _). rewrite IHK //.
      have -> : phd (psepr y) -:: ptl (psepr y) = psepr y by destruct (psepr y).
      apply psep_app.
    - by rewrite IHK // -surjective_pairing.
    - rewrite /psum_proj_or. revert Hin. case_match eqn:Hs; [|done]. intros Hin.
      rewrite IHK //. by rewrite -(psum_proj_Some _ _ _ Hs).
    - by rewrite IHK // uniq_bor_set_current_id.
    - by rewrite IHK // -surjective_pairing.
    - by rewrite IHK // uniq_bor_set_current_id.
    - destruct Hin as (_ & _ & Hin & _). by rewrite IHK // take_drop.
    - destruct Hin as (_ & _ & _ & Hin). by rewrite IHK // take_drop.
    - destruct Hin as [Hl Hin]. rewrite IHK //. destruct y as [|y0 [|]]; done.
    - by rewrite IHK // array_to_list_parray parray_set_to_list.
    - destruct Hin as (_ & Hin). revert Hin. case_match eqn:Hs; [|done]. intros Hin.
      rewrite (union_get_Some _ _ _ _ Hs) IHK //. rewrite -{1}(union_get_Some i y _ w Hs).
      by eapply union_put_get.
    - done.
    - destruct Hin as (_ & _ & Hl & Hin).
      rewrite IHK // array_to_list_parray parray_to_list_set // -Hl take_drop //.
    - destruct Hin as (_ & Hk & _ & Hin). rewrite IHK //. by apply list_insert_nth_id.
  Qed.

  (** The equations of the folded types of the slice steps of [K] (part of [lty_vin], see
      there), with the hole [lt]. *)
  Fixpoint pctx_feq {𝔅 𝔄} (K: pctx 𝔅 𝔄) : lty 𝔅 → Prop :=
    match K in pctx 𝔅 𝔄 return lty 𝔅 → Prop with
    | PHole => λ _, True
    | GPField _ _ _ K _ | GPOwn _ _ K | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | PUniq _ K | PShr _ K
    | PResUniq _ K | PElem _ K | POpened _ _ _ K => λ lt, pctx_feq K lt
    | PConcatL K r _ => λ lt, lty_fold (pctx_plug K lt) = lty_fold r ∧ pctx_feq K lt
    | PConcatR l K _ => λ lt, lty_fold l = lty_fold (pctx_plug K lt) ∧ pctx_feq K lt
    | PAsSlice _ ty K => λ lt, lty_fold (pctx_plug K lt) = slice_ty ty ∧ pctx_feq K lt
    | PAsArray k ty _ K => λ lt, lty_fold (pctx_plug K lt) = array_ty k ty ∧ pctx_feq K lt
    | PSliceAt lt0 _ _ K => λ lt, lty_fold (pctx_plug K lt) = lty_fold lt0 ∧ pctx_feq K lt
    end.

  Lemma pctx_feq_fold {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    lty_fold lt' = lty_fold lt → pctx_feq K lt' ↔ pctx_feq K lt.
  Proof.
    intros Hf. induction K; simpl; try done; try by apply IHK.
    all: by rewrite (lty_fold_plug_eq' K lt' lt) // IHK.
  Qed.

  Lemma lty_vin_plug {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt y :
    lty_vin (pctx_plug K lt) y ↔ pctx_vin K y ∧ lty_vin lt (pctx_get K y) ∧ pctx_feq K lt.
  Proof.
    induction K in y, lt |- *; [simpl; naive_solver| |simpl; try by rewrite IHK..].
    - cbn [pctx_plug pctx_vin pctx_get pctx_feq]. rewrite lty_vin_struct ltys_vin_app /= IHK.
      naive_solver.
    - rewrite /psum_proj_or. destruct (psum_proj i y); [by rewrite IHK|naive_solver].
    - rewrite IHK. naive_solver.
    - rewrite IHK. naive_solver.
    - destruct y as [|y0 [|]]; simpl; rewrite ?IHK; [naive_solver| |naive_solver].
      rewrite Forall_singleton IHK. naive_solver.
    - rewrite IHK. naive_solver.
    - match goal with |- _ ↔ ?R => change (lty_vin (UnionLty UL tyl
        (hlist_set os i (Some (pctx_plug K lt)))) y ↔ R) end.
      rewrite lty_vin_union /union_get. split.
      + intros Ht. destruct (Ht i _ (hlookup_hlist_set _ _ _)) as (z & Hz & Hv).
        rewrite IHK in Hv. rewrite Hz /=. split; [split; [|naive_solver]|naive_solver].
        intros j lt' Hne Hj. apply Ht. by rewrite hlookup_hlist_set_ne.
      + intros [[Hs Hm] [Hl Hf]]. destruct (y.2 -!! i) as [z|] eqn:Hz; [|done]. simpl in Hl.
        intros j lt' Hj. destruct (decide (j = i)) as [->|Hne].
        * rewrite hlookup_hlist_set in Hj. injection Hj as <-. exists z.
          split; [done|]. rewrite IHK. naive_solver.
        * rewrite hlookup_hlist_set_ne // in Hj. by apply Hs.
    - naive_solver.
    - rewrite IHK. naive_solver.
    - split.
      + intros (Hok & Hk & Hfx & H). have Hn := nth_lookup_lt y (px_len px 0) w Hk.
        have := H _ _ Hn. destruct (decide (px_len px 0 = px_len px 0)) as [_|]; [|done].
        rewrite IHK. intros (? & ? & ?). split_and!; try done.
        intros j x Hj Hx. have := H j x Hx. by destruct (decide (j = px_len px 0)).
      + intros [(Hok & Hk & Hs & Hin) [Hv [Hfx Hf]]]. split_and!; [done|done|done|].
        intros j x Hx. destruct (decide (j = px_len px 0)) as [->|Hj]; [|by apply (Hs j)].
        rewrite (nth_lookup_Some _ _ _ _ Hx) in Hin Hv. apply IHK. done.
  Qed.

  (** Changing the hole for one of the same folded type, of its variants. *)
  Lemma lty_vin_plug_change {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' y :
    lty_fold lt' = lty_fold lt → (lty_vin lt (pctx_get K y) → lty_vin lt' (pctx_get K y)) →
    lty_vin (pctx_plug K lt) y → lty_vin (pctx_plug K lt') y.
  Proof.
    intros Hf Hv. rewrite !lty_vin_plug (pctx_feq_fold K lt' lt) //. naive_solver.
  Qed.

End pctx_vin.

(** * Paths below a shared reference *)

(** * Guards of the bytes of arrays from those of their elements *)

Section array_grd.
  Context `{!typeG Σ}.

  (** The guards of the frozen bytes of the fields of an array are those of its elements. *)
  Lemma fields_frz_grd_array G F k {𝔄} (ty: type 𝔄) n j (xs: plist (~~) (replicate n 𝔄)) l :
    fields_frz_grd G F k l ((λ i, i * syn_bsize 𝔄)%nat <$> seq j n) (hreplicate n ty) xs ⊣⊢
    [∗ list] i ↦ x ∈ parray_to_list xs, bytes_grd G F k ty (l +ₗ ((j + i) * syn_bsize 𝔄)%nat) x.
  Proof.
    revert j. induction n as [|n IH]; intros j; simpl; [done|].
    destruct xs as [x xs]. rewrite parray_to_list_cons big_sepL_cons Nat.add_0_r.
    setoid_rewrite Nat.add_succ_r. by rewrite -(IH xs (S j)).
  Qed.

  (** The same at given frozen bytes. *)
  Lemma fields_frz_xgrd_array G F k {𝔄} (ty: type 𝔄) n j (xs: plist (~~) (replicate n 𝔄)) l fbss :
    fields_frz_xgrd G F k l ((λ i, i * syn_bsize 𝔄)%nat <$> seq j n) (hreplicate n ty) xs fbss ⊣⊢
    [∗ list] i ↦ x; fb ∈ parray_to_list xs; fbss,
      bytes_xgrd G F k ty (l +ₗ ((j + i) * syn_bsize 𝔄)%nat) x fb.
  Proof.
    revert j fbss. induction n as [|n IH]; intros j fbss; simpl.
    - destruct fbss; simpl; iSplit; by iIntros.
    - destruct xs as [x xs]. rewrite parray_to_list_cons.
      destruct fbss as [|fb fbss]; [done|]. rewrite big_sepL2_cons Nat.add_0_r.
      setoid_rewrite Nat.add_succ_r. by rewrite -(IH xs (S j)).
  Qed.

  (** The padding of an array is empty: only its alignment. *)
  Lemma struct_vpad_at_array n 𝔄 pm l :
    thin_ptr_aligned l (syn_align 𝔄) →
    ⊢ struct_vpad_at (array_lay n 𝔄) false (replicate n 𝔄) pm l
        (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
  Proof.
    intros Hal. rewrite /struct_vpad_at /pad_own_at. iSplit; [|by rewrite syn_align_array].
    have Hsz : struct_size (array_lay n 𝔄) (replicate n 𝔄) = (n * syn_bsize 𝔄)%nat.
    { by rewrite /struct_size struct_lay_array_syn. }
    rewrite length_replicate. iSplit; [done|]. iApply big_sepL_intro. iIntros "!>" (i b Hb).
    apply lookup_replicate in Hb as [_ Hi]. rewrite Hsz in Hi.
    by rewrite decide_True; [|apply in_field_array].
  Qed.

  (** The guards of the frozen bytes of the elements of an array combine into a guard of its
      bytes. *)
  Lemma bytes_grd_array_r {𝔄} G F k n `{!ArrayLen n} (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) :
    thin_ptr_aligned l (syn_align 𝔄) → ptr_valid_range l (n * syn_bsize 𝔄) →
    ([∗ list] j ↦ x ∈ array_to_list xs, bytes_grd G F k ty (l +ₗ (j * syn_bsize 𝔄)%nat) x) -∗
    bytes_grd G F k (array_ty n ty) l xs.
  Proof.
    iIntros (Hal Hv) "#Gs".
    iApply (bytes_grd_struct_r _ _ _ (array_lay n 𝔄) _ (hreplicate n ty) with "[] [%] []").
    - rewrite struct_offsets_array /array_offsets fields_frz_grd_array. done.
    - by rewrite /struct_size struct_lay_array_syn.
    - iExists (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
      iApply (guards_weaken_rhs_wand with "[]"); [iApply (guards_true _ G)|].
      iIntros "!> _". iSplitR; [by iApply struct_vpad_at_array|by iIntros].
  Qed.

  (** The same at the frozen bytes of the elements: the concatenation of their bytes. *)
  Lemma bytes_xgrd_array_r {𝔄} G F k n `{!ArrayLen n} (ty: type 𝔄) l (xs: ~~(arrayₛ n 𝔄)) fbss :
    thin_ptr_aligned l (syn_align 𝔄) → ptr_valid_range l (n * syn_bsize 𝔄) →
    Forall (λ fb, length fb = syn_bsize 𝔄) fbss →
    ([∗ list] j ↦ x; fb ∈ array_to_list xs; fbss, bytes_xgrd G F k ty (l +ₗ (j * syn_bsize 𝔄)%nat) x fb) -∗
    bytes_xgrd G F k (array_ty n ty) l xs (concat fbss).
  Proof.
    iIntros (Hal Hv Hls) "#Gs". iDestruct (big_sepL2_length with "Gs") as %Hlen.
    rewrite length_array_to_list in Hlen.
    set bs : list abyte := replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant.
    have Hsz : struct_size (array_lay n 𝔄) (replicate n 𝔄) = (n * syn_bsize 𝔄)%nat.
    { by rewrite /struct_size struct_lay_array_syn. }
    have Hfill : fill_fields (zip (struct_offsets (array_lay n 𝔄) (replicate n 𝔄)) fbss) (inr <$> bs) =
      concat fbss.
    { rewrite struct_offsets_array /array_offsets Hlen fill_fields_stride //.
      by rewrite length_fmap length_replicate Hsz Hlen. }
    rewrite -Hfill.
    iApply (bytes_xgrd_struct_r _ _ _ (array_lay n 𝔄) _ (hreplicate n ty) with "[] [%] []").
    - rewrite struct_offsets_array /array_offsets fields_frz_xgrd_array. done.
    - by rewrite Hsz.
    - iApply (guards_weaken_rhs_wand with "[]"); [iApply (guards_true _ G)|].
      iIntros "!> _". iSplitR; [by iApply struct_vpad_at_array|by iIntros].
  Qed.

  (** Shared views at types whose slices are equal are equal. *)
  Lemma shr_view_slice_ty_eq {𝔄} κ (T T': type 𝔄) y d g tid l :
    slice_ty T = slice_ty T' → shr_view κ T y d g tid l ⊢ shr_view κ T' y d g tid l.
  Proof.
    intros Heq. rewrite /shr_view (vbytes_grd_same _ _ _ T T').
    have H1 := f_equal (λ t: type (sliceₛ 𝔄), ty_shr t κ [y] d g tid) Heq.
    simpl in H1.
    iIntros "(B & S)". iFrame "B".
    iAssert (ty_shr T κ y d g tid ∗ emp)%I with "[S]" as "S"; [by iFrame|].
    rewrite H1. iDestruct "S" as "[$ _]".
  Qed.

  (** The shared views of the elements of an array give its shared view. *)
  Lemma shr_view_array_of_slice_view {𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄))
      d g tid l :
    syn_sized 𝔄 → thin_ptr_aligned l (syn_align 𝔄) → ptr_valid_range l (n * syn_bsize 𝔄) →
    slice_view κ ty (array_to_list xs) d g tid l -∗ shr_view κ (array_ty n ty) xs d g tid l.
  Proof.
    intros Hnz Hal Hv. have ? : Sized 𝔄 by done.
    rewrite shr_view_sized array_ty_shr_slice /slice_view.
    setoid_rewrite shr_view_sized. iIntros "#V". iSplit.
    - iApply bytes_grd_array_r; [done..|]. iApply (big_sepL_impl with "V").
      iIntros "!>" (???) "($ & _)".
    - iApply (big_sepL_impl with "V"). iIntros "!>" (???) "(_ & $)".
  Qed.

  (** The guards of the frozen bytes of the elements of a nonempty array combine into a guard
      of its bytes: the range is that of the first and the last element, the alignment that of
      the first element. *)
  Lemma bytes_grd_array_of_elems {𝔄} G F k n `{!ArrayLen n} (ty: type 𝔄) l
      (xs: ~~(arrayₛ n 𝔄)) :
    0 < n →
    ([∗ list] j ↦ x ∈ array_to_list xs, bytes_grd G F k ty (l +ₗ (j * syn_bsize 𝔄)%nat) x) -∗
    bytes_grd G F k (array_ty n ty) l xs.
  Proof.
    iIntros (Hn) "#Gs".
    destruct (lookup_lt_is_Some_2 (array_to_list xs) 0) as [x0 Hx0];
      [rewrite length_array_to_list; lia|].
    destruct (lookup_lt_is_Some_2 (array_to_list xs) (n - 1)) as [x1 Hx1];
      [rewrite length_array_to_list; lia|].
    iDestruct (big_sepL_lookup with "Gs") as "G0"; [exact Hx0|].
    iDestruct (big_sepL_lookup with "Gs") as "G1"; [exact Hx1|].
    iDestruct (bytes_grd_valid with "G0") as %Hv0. iDestruct (bytes_grd_valid with "G1") as %Hv1.
    rewrite ty_bsize_eq in Hv0 Hv1.
    have Hv : ptr_valid_range l (n * syn_bsize 𝔄).
    { revert Hv0 Hv1. rewrite /ptr_valid_range /shift_thin_ptr /=. nia. }
    iApply (bytes_grd_struct_r _ _ _ (array_lay n 𝔄) _ (hreplicate n ty) with "[] [%] []").
    - rewrite struct_offsets_array /array_offsets fields_frz_grd_array. done.
    - by rewrite /struct_size struct_lay_array_syn.
    - iExists (replicate (struct_size (array_lay n 𝔄) (replicate n 𝔄)) inhabitant).
      iDestruct "G0" as "[_ (%fbs & G0)]". rewrite Nat.mul_0_l shift_thin_ptr_0_nat.
      iApply (guards_weaken_rhs_wand with "G0"). iIntros "!> B".
      iDestruct (bytes_frz_aligned with "B") as %Hal. rewrite ty_align_eq in Hal.
      iSplitR; [by iApply struct_vpad_at_array|by iIntros "_"].
  Qed.

  (** The shared views of the elements of a nonempty array give its shared view. *)
  Lemma shr_view_array_of_elems {𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) (xs: ~~(arrayₛ n 𝔄))
      d g tid l :
    syn_sized 𝔄 → 0 < n →
    slice_view κ ty (array_to_list xs) d g tid l -∗ shr_view κ (array_ty n ty) xs d g tid l.
  Proof.
    intros Hnz Hn. have ? : Sized 𝔄 by done.
    rewrite shr_view_sized array_ty_shr_slice /slice_view.
    setoid_rewrite shr_view_sized. iIntros "#V". iSplit.
    - iApply bytes_grd_array_of_elems; [done..|]. iApply (big_sepL_impl with "V").
      iIntros "!>" (???) "($ & _)".
    - iApply (big_sepL_impl with "V"). iIntros "!>" (???) "(_ & $)".
  Qed.
End array_grd.

Section pctx_shr.
  Context `{!typeG Σ}.

  Lemma pctx_vin_sum_inv {EL 𝔅 𝔄l} (tyl: typel 𝔄l) i w (K: pctx 𝔅 (𝔄l !!ₗ i)) y :
    pctx_vin (PSum EL tyl i w K) y → ∃ z, y = pinj i z ∧ pctx_vin K z.
  Proof.
    simpl. destruct (psum_proj i y) as [z|] eqn:Hs; [|done]. intros ?.
    exists z. split; [by apply psum_proj_Some|done].
  Qed.

  Lemma pctx_vin_union_inv {UL 𝔅 𝔄l} (tyl: typel 𝔄l) os i w (K: pctx 𝔅 (𝔄l !!ₗ i)) y :
    pctx_vin (PUnionF UL tyl os i w K) y → ∃ z, y.2 -!! i = Some z ∧ pctx_vin K z.
  Proof. simpl. destruct (y.2 -!! i) as [z|]; [|naive_solver]. intros [_ ?]. by exists z. Qed.

  (** The guard (by [G], with [k] laters) of the bytes of a pointer cell at [l] to [l'], of the
      valid metadata of the value [z] of its referent; the referent is at a valid range and has
      the alignment and the vtables of the metadata ([vptr_okm]). *)
  Definition ptr_sgrd {𝔄'} (G: iProp Σ) (k: nat) (l l': thin_ptr) (z: ~~𝔄') : iProp Σ :=
    ∃ pm, ⌜pm_kind pm = syn_kind 𝔄' ∧ pm = syn_pmeta z ∧ pm_valid pm⌝ ∗
      ⌜ptr_valid_range l' (syn_vbsize z)⌝ ∗ vptr_okm 𝔄' l' pm ∗ ptr_vgrd G k l l' pm.

  Global Instance ptr_sgrd_persistent {𝔄'} G k l l' (z: ~~𝔄') : Persistent (ptr_sgrd G k l l' z).
  Proof. apply _. Qed.

  (** The guards (by [G], with [k] laters) of the bytes of the pointers on the path. *)
  Fixpoint pctx_sguards {𝔅 𝔄} (K: pctx 𝔅 𝔄) (n k: nat) (G: iProp Σ) : ~~𝔄 → thin_ptr → iProp Σ :=
    match K in pctx 𝔅 𝔄 return ~~𝔄 → thin_ptr → iProp Σ with
    | PHole => λ _ _, True
    | @GPField _ _ _ 𝔄lb 𝔄 𝔄la Lay u _ K _ => λ y l,
        pctx_sguards K n k G (phd (psepr y)) (l +ₗ struct_goffset Lay u (𝔄lb ++ 𝔄 :: 𝔄la) (syn_pmeta y) (length 𝔄lb))
    (* An owned pointer, a unique borrow, a shared reference or a resolved unique borrow: a
       pointer of the metadata of its pointee or referent (an owned pointer below a shared
       reference is fat for a slice pointee, [own_ty]). *)
    | GPOwn _ _ K => λ y l,
        ptr_sgrd G k l y.1.1 y.2 ∗ pctx_sguards K n k G y.2 y.1.1
    | @PSum _ _ _ 𝔄l EL _ i w K => λ y l,
        pctx_sguards K n k G (psum_proj_or i y w)
          (l +ₗ enum_offset EL 𝔄l i)
    | @PUnionF _ _ _ 𝔄l UL _ _ i w K => λ y l,
        pctx_sguards K n k G (union_get i y w)
          (l +ₗ union_offset UL 𝔄l i)
    | PUniq _ K => λ y l,
        ptr_sgrd G k l (uniq_bor_thin_ptr y) (uniq_bor_current y) ∗
        pctx_sguards K n k G (uniq_bor_current y) (uniq_bor_thin_ptr y)
    | PShr _ K => λ y l,
        ptr_sgrd G k l y.1 y.2 ∗ pctx_sguards K n k G y.2 y.1
    | PResUniq _ K => λ y l,
        ptr_sgrd G k l (uniq_bor_thin_ptr y) (uniq_bor_current y) ∗
        pctx_sguards K n k G (uniq_bor_current y) (uniq_bor_thin_ptr y)
    (* Slice places: as for [pctx_ptrs]. *)
    | PConcatL K _ px => λ ys l, ⌜px_ok px ∧ px_len px (length ys) ≤ length ys⌝ ∗
        pctx_sguards K n k G (take (px_len px (length ys)) ys) l
    | @PConcatR _ _ _ 𝔄' _ K px => λ ys l, ⌜px_ok px ∧ px_len px (length ys) ≤ length ys⌝ ∗
        pctx_sguards K n k G (drop (px_len px (length ys)) ys) (l +ₗ (px_len px (length ys) * syn_bsize 𝔄')%nat)
    | PElem w K => λ ys l, ⌜length ys = 1⌝ ∗ pctx_sguards K n k G (hd w ys) l
    | PAsSlice _ _ K => λ ys l, pctx_sguards K n k G (array_to_list ys) l
    | PAsArray m _ w K => λ ys l, ⌜length ys = m⌝ ∗ pctx_sguards K n k G (parray_set m w ys) l
    | POpened _ _ _ K => pctx_sguards K n k G
    | @PSliceAt _ _ _ 𝔄' _ px w K => λ ys l, ⌜px_ok px ∧ px_len px 0 < length ys⌝ ∗
        pctx_sguards K n k G (nth (px_len px 0) ys w) (l +ₗ (px_len px 0 * syn_bsize 𝔄')%nat)
    end%I.

  Global Instance pctx_sguards_persistent {𝔅 𝔄} (K: pctx 𝔅 𝔄) n k G y l :
    Persistent (pctx_sguards K n k G y l).
  Proof. induction K in y, l |- *; apply _. Qed.

  (** The static alignment of the hole of an aligned place at a valid range (as
      [pctx_ptrs_aligned]). *)
  Lemma pctx_sguards_aligned {𝔅 𝔄} (K: pctx 𝔅 𝔄) n k G y l :
    pctx_sized K →
    pctx_sguards K n k G y l -∗
    ⌜ptr_valid_range l (syn_vbsize y) → thin_ptr_aligned l (syn_align 𝔄) →
      thin_ptr_aligned (pctx_thin_ptr K n y l) (syn_align 𝔅)⌝.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l' K IH px|𝔅 𝔄s w K IH
      |𝔅 𝔄s n' Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH]
      in y, l |- *; simpl; intros HS.
    - iIntros "_". by iPureIntro.
    - iIntros "S". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros Hl Hal.
      apply IH'; [by apply struct_field_vbound|].
      apply thin_ptr_aligned_gfield; [by eapply gstruct_vbsize_lm_valid|done].
    - iIntros "[(%pm & _ & %Hr & [%Ha _] & _) S]". apply lm_vmty_aligned in Ha.
      iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "S". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros Hl Hal.
      have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
      apply IH'; [|by apply thin_ptr_aligned_enum_payload].
      rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /psum_proj_or. exact Hl'.
    - iIntros "[(%pm & _ & %Hr & [%Ha _] & _) S]". apply lm_vmty_aligned in Ha.
      iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "[(%pm & _ & %Hr & [%Ha _] & _) S]". apply lm_vmty_aligned in Ha.
      iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - destruct HS as [_ HS].
      iIntros "[(%pm & _ & %Hr & [%Ha _] & _) S]". apply lm_vmty_aligned in Ha.
      iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros _ _. by apply IH'.
    - iIntros "([_ %Hk] & S)". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'; [|done]. eapply ptr_valid_range_le; [exact Hl|]. simpl.
      rewrite length_take_le //. by apply Nat.mul_le_mono_r.
    - iIntros "(%Hp & S)". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'; [|by apply thin_ptr_aligned_slice_shift].
      eapply ptr_valid_range_shift; [exact Hl|]. simpl.
      destruct Hp as (_ & Hk). rewrite length_drop -Nat.mul_add_distr_r.
      apply Nat.mul_le_mono_r. apply (le_add_sub_le _ _ Hk).
    - destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs.
      iIntros "(%Hp & S)". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro.
      intros Hl Hal. simpl in Hl. rewrite Hp Nat.mul_1_l in Hl. apply IH'.
      + by rewrite syn_vbsize_sized.
      + by rewrite -syn_align_slice.
    - iIntros "S". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros Hl Hal.
      apply IH'; [simpl; by rewrite length_array_to_list -syn_bsize_array|].
      rewrite syn_align_array in Hal.
      destruct (syn_align_slice_or 𝔄s) as [Hs| ->]; [|apply thin_ptr_aligned_1].
      have ? : Sized 𝔄s := Hs. by rewrite syn_align_slice.
    - iIntros "S". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro. intros Hl Hal.
      have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply union_offset_bound. }
      apply IH'; [|by apply thin_ptr_aligned_union_field].
      rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /union_get. exact Hl'.
    - iIntros "S". iApply (IH with "S"). done.
    - destruct HS as [Hs HS]. have ? : Sized Aa := Hs.
      iIntros "(%Hk & S)". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'.
      + rewrite (_: ∀ y: ~~(arrayₛ ka Aa), syn_vbsize y = syn_bsize (arrayₛ ka Aa)) //.
        rewrite syn_bsize_array -Hk. exact Hl.
      + by rewrite syn_align_array -syn_align_slice.
    - destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs.
      iIntros "([_ %Hk] & S)". iDestruct (IH _ _ HS with "S") as %IH'. iPureIntro.
      intros Hl Hal. apply IH'.
      + rewrite syn_vbsize_sized; [|exact Hs]. eapply ptr_valid_range_shift; [exact Hl|]. simpl.
        rewrite -Nat.mul_succ_l. apply Nat.mul_le_mono_r. exact Hk.
      + rewrite -syn_align_slice. by apply thin_ptr_aligned_slice_shift.
  Qed.

  (** The evaluation of the place of the hole of [K] (at flag [false], for its address), from
      that of its root [r], by loading the pointers on the path with the guards of the shared
      views; [c]: the evaluation has the metadata of the root, that of its value [y] (with the
      facts of [y] that the tail steps of a trait-object kind need, [tail_vfacts]). *)
  Lemma pctx_sguards_pe_wp {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n k (G: iProp Σ) y (l: thin_ptr) r (c: bool)
      (Φ: thin_ptr → iProp Σ) :
    ↑NllftG ⊆ E → pe_nonval r → pctx_mokb K c false →
    pe_wp (pctx_mflag K false && c) E r (λ l0 pm0,
      ⌜l0 = l ∧ (c → pm0 = syn_pmeta y ∧ pm_valid pm0)⌝ ∗ tail_vfacts c y l ∗
      pctx_sguards K n k G y l ∗ £(2 * k * pctx_dlev K) ∗ G ∗ (G -∗ Φ (pctx_thin_ptr K n y l))) -∗
    pe_wp false E (pctx_place K r) (λ l' _, Φ l').
  Proof.
    intros HE.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH
      |𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄' K IH r' px|𝔅 𝔄' l' K IH px|𝔅 𝔄' w K IH
      |𝔅 𝔄' n' ? ty K IH|𝔅 𝔄l UL tyl os i w K IH|𝔅 𝔄' ty κo κl K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in y, l, r, c |- *;
      intros Hr Hmok; cbn [pctx_sguards pctx_place pctx_thin_ptr pctx_mflag pctx_mokb pctx_fat pctx_dlev andb] in *.
    - (* PHole *)
      iIntros "H". iApply (pe_wp_flag_eq (false && c)); [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] (_ & _ & _ & G & HΦ)]".
      by iApply "HΦ".
    - (* GPField *)
      destruct Hmok as [Hdc Hmok].
      iIntros "H".
      iApply (IH (phd (psepr y)) (l +ₗ struct_goffset L u (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta y) (length 𝔄lb))
        _ (u && hnilb la && c)); [by case_match|done|].
      destruct (u && hnilb la && bool_decide (syn_kind 𝔄f = MKVtable)) eqn:Ht.
      + (* The tail of a trait-object kind, at the offset computed from the metadata. *)
        have ? := Hdc I. subst c.
        destruct (pctx_field_pm L u la y true (syn_pmeta y) (λ _, eq_refl)) as [_ H2].
        destruct u; [|done]. destruct la as [|? ? ? ?]; [|done].
        apply andb_prop in Ht as [_ Hk%bool_decide_eq_true]. cbn [pe_wp].
        iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite ?andb_true_r|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [#T R]]".
        destruct (Hc I) as [-> Hpv].
        iDestruct (tail_vfacts_field L true 𝔄lb 𝔄f [] +[] y true l with "T") as "Tf".
        rewrite {1}/tail_vfacts bool_decide_true; [|cbn [syn_kind]; by rewrite fmap_app /= last_snoc].
        iDestruct "T" as "[#Vx %Hv]".
        iDestruct (tail_step_tok E L 𝔄lb 𝔄f y l Hk Hv with "Vx") as "[$ (%a & %Ha & Tok)]".
        destruct Ha as (Ha0 & Har & Hoffset). iExists a. iSplit; [done|]. iFrame "Tok Tf R".
        iPureIntro. rewrite Hoffset. split; [done|]. intros _.
        cbn [andb] in H2. rewrite Hk in H2. split; [by apply H2|done].
      + (* A field at a static offset. *)
        cbn [pe_wp].
        iDestruct (pe_wp_flag_eq _ ((pctx_mflag K false && (u && hnilb la && c)) &&
          bool_decide ((if u && hnilb la then syn_kind 𝔄f else MKThin) ≠ MKThin)) with "H") as "H".
        { clear IH. destruct (pctx_mflag K false), c, (u && hnilb la); simpl;
            rewrite ?andb_true_r ?andb_false_r; try done; by rewrite bool_decide_false. }
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [#T R]]".
        iDestruct (tail_vfacts_field L u 𝔄lb 𝔄f 𝔄la la y c l with "T") as "$". iFrame "R".
        destruct (pctx_field_pm L u la y c pmr (λ h, proj1 (Hc h))) as [H1 H2]. iPureIntro. split.
        { intros Hm. apply H1. revert Hm. destruct (pctx_mflag K false); simpl; tauto. }
        split; [by rewrite (struct_goffset_field_static L u 𝔄lb 𝔄f 𝔄la la PMThin (syn_pmeta y))|].
        intros Hc'. split; [by apply H2|].
        destruct (if u && hnilb la then syn_kind 𝔄f else MKThin); [exact I| |];
          (refine (proj2 (Hc _)); revert Hc'; clear IH; destruct u, (hnilb la), c; naive_solver).
    - (* POwn *)
      iIntros "H". iApply (IH y.2 y.1.1 _ true); [done|done|].
      rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[] H").
      iIntros (lr pmr) "[[-> _] [_ ([(%pm & (%Hk & -> & %Hpv) & %Hrv & #Vp & #Gp) Gs] & £ & G & HΦ)]]".
      iDestruct (lc_weaken (2 * k + 2 * k * pctx_dlev K) with "£") as "[£1 £]"; [lia|].
      rewrite -Hk. iApply (wp_ptr_vload_guarded with "Gp G £1"); [done|]. iIntros "G".
      iExists y.1.1, (syn_pmeta y.2). iSplit; [done|].
      (iSplitR; [rewrite Hk; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]) || (rewrite Hk; iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]).
      iFrame "Gs £ G HΦ". iSplit; [iPureIntro; split; [done|by intros _]|].
      by iApply (tail_vfacts_intro with "Vp").
    - (* PSum *)
      iIntros "H". iApply (IH _ _ _ false); [done|done|]. cbn [pe_wp andb].
      iApply (pe_wp_flag_eq false); [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
      iSplit; [iPureIntro; intros _ Hk; by destruct Hk|]. iFrame "R".
      first [iSplit; [iPureIntro; split; [done|by intros []]|iApply tail_vfacts_false]
        |iPureIntro; split; [done|by intros []]].
    - (* PUniq *)
      iIntros "H". iApply (IH (uniq_bor_current y) (uniq_bor_thin_ptr y) _ true); [done|done|].
      rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[] H").
      iIntros (lr pmr) "[[-> _] [_ ([(%pm & (%Hk & -> & %Hpv) & %Hrv & #Vp & #Gp) Gs] & £ & G & HΦ)]]".
      iDestruct (lc_weaken (2 * k + 2 * k * pctx_dlev K) with "£") as "[£1 £]"; [lia|].
      rewrite -Hk. iApply (wp_ptr_vload_guarded with "Gp G £1"); [done|]. iIntros "G".
      iExists (uniq_bor_thin_ptr y), (syn_pmeta (uniq_bor_current y)). iSplit; [done|].
      (iSplitR; [rewrite Hk; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]) || (rewrite Hk; iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]).
      iFrame "Gs £ G HΦ". iSplit; [iPureIntro; split; [done|by intros _]|].
      by iApply (tail_vfacts_intro with "Vp").
    - (* PShr *)
      iIntros "H". iApply (IH y.2 y.1 _ true); [done|done|].
      rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[] H").
      iIntros (lr pmr) "[[-> _] [_ ([(%pm & (%Hk & -> & %Hpv) & %Hrv & #Vp & #Gp) Gs] & £ & G & HΦ)]]".
      iDestruct (lc_weaken (2 * k + 2 * k * pctx_dlev K) with "£") as "[£1 £]"; [lia|].
      rewrite -Hk. iApply (wp_ptr_vload_guarded with "Gp G £1"); [done|]. iIntros "G".
      iExists y.1, (syn_pmeta y.2). iSplit; [done|].
      (iSplitR; [rewrite Hk; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]) || (rewrite Hk; iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]).
      iFrame "Gs £ G HΦ". iSplit; [iPureIntro; split; [done|by intros _]|].
      by iApply (tail_vfacts_intro with "Vp").
    - (* PResUniq *)
      iIntros "H". iApply (IH (uniq_bor_current y) (uniq_bor_thin_ptr y) _ true); [done|done|].
      rewrite pe_wp_deref_nl //. iApply (pe_wp_mono with "[] H").
      iIntros (lr pmr) "[[-> _] [_ ([(%pm & (%Hk & -> & %Hpv) & %Hrv & #Vp & #Gp) Gs] & £ & G & HΦ)]]".
      iDestruct (lc_weaken (2 * k + 2 * k * pctx_dlev K) with "£") as "[£1 £]"; [lia|].
      rewrite -Hk. iApply (wp_ptr_vload_guarded with "Gp G £1"); [done|]. iIntros "G".
      iExists (uniq_bor_thin_ptr y), (syn_pmeta (uniq_bor_current y)). iSplit; [done|].
      (iSplitR; [rewrite Hk; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]) || (rewrite Hk; iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_okm_dok with "Vp"); [done|by eapply syn_vbsize_tvalid]|]).
      iFrame "Gs £ G HΦ". iSplit; [iPureIntro; split; [done|by intros _]|].
      by iApply (tail_vfacts_intro with "Vp").
    - (* PConcatL *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H". iApply (IH _ _ _ c); [done|done|].
      cbn [pe_wp]. iSplitR; [by iPureIntro|].
      iApply (pe_wp_flag_eq (pctx_mflag K false && px_end px && c));
        [clear IH; by destruct (pctx_mflag K false), (px_end px), c|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ ([[%Hok %Hle] Gs] & R)]]".
      rewrite /tail_vfacts bool_decide_false // andb_false_r.
      iFrame "Gs R". iPureIntro. split; [done|].
      destruct c.
      * destruct (Hc I) as [-> Hv].
        split; [intros _; by exists (length y)|].
        split; [done|]. intros _. simpl. rewrite length_take_le //. split; [done|].
        apply (pm_valid_len_le (length y)); [done|exact Hv].
      * destruct (pctx_mflag K false && px_end px) eqn:Hmx; [by have := He eq_refl|].
        split; [by destruct (pctx_mflag K false)|]. split; [done|by intros []].
    - (* PConcatR *)
      destruct Hmok as [He [Hpx Hmok]].
      iIntros "H". iApply (IH _ _ _ c); [done|done|].
      cbn [pe_wp]. iSplitR; [by iPureIntro|].
      destruct c.
      * iApply (pe_wp_flag_eq ((pctx_mflag K false || px_end px) && true));
          [by destruct (pctx_mflag K false), (px_end px)|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ ([[%Hok %Hle] Gs] & R)]]".
        rewrite /tail_vfacts bool_decide_false // andb_false_r. iFrame "Gs R".
        destruct (Hc I) as [-> Hv]. iPureIntro. simpl.
        split; [done|]. split; [intros _; by exists (length y)|]. split; [done|].
        intros _. rewrite length_drop. split; [done|].
        apply (pm_valid_len_le (length y)); [lia|exact Hv].
      * destruct (px_end px) eqn:Hend; [by have := He eq_refl|].
        iApply (pe_wp_flag_eq ((pctx_mflag K false || false) && false)); [by destruct (pctx_mflag K false)|].
        iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ ([[%Hok %Hle] Gs] & R)]]".
        destruct pmr as [|nn|]; simpl;
          [rewrite (px_len_nend px 0 (length y) Hend)|rewrite (px_len_nend px nn (length y) Hend)
          |rewrite (px_len_nend px 0 (length y) Hend)];
          rewrite /tail_vfacts bool_decide_false // andb_false_r;
          iFrame "Gs R"; iPureIntro; (split; [done|]);
          (split; [by destruct (pctx_mflag K false)|]); (split; [done|by intros []]).
    - (* PElem *)
      iIntros "H". iApply (IH _ _ _ false); [done|done|]. cbn [pe_wp].
      iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ ([_ Gs] & R)]]".
      iFrame "Gs R". first [iSplit; [iPureIntro; split; [done|by intros []]|iApply tail_vfacts_false]
        |iPureIntro; split; [done|by intros []]].
    - (* PAsSlice *)
      iIntros "H". iApply (IH _ _ _ true); [done|done|].
      cbn [pe_wp]. iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]". iFrame "R".
      iPureIntro. split; [done|]. intros _. rewrite /= length_array_to_list. split; [done|].
      by apply pm_valid_array_len.
    - (* PUnionF *)
      iIntros "H". iApply (IH _ _ _ false); [done|done|]. cbn [pe_wp andb].
      iApply (pe_wp_flag_eq false); [by destruct (pctx_mflag K false)|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ R]]".
      iSplit; [iPureIntro; intros _ Hk; by destruct Hk|]. iFrame "R".
      first [iSplit; [iPureIntro; split; [done|by intros []]|iApply tail_vfacts_false]
        |iPureIntro; split; [done|by intros []]].
    - (* POpened *)
      iIntros "H". by iApply (IH with "H").
    - (* PAsArray *)
      iIntros "H". iApply (IH _ _ _ false); [done|done|]. cbn [pe_wp].
      iDestruct (pe_wp_flag_eq _ false with "H") as "H"; [done|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> _] [_ ([_ Gs] & R)]]".
      iFrame "Gs R". first [iSplit; [iPureIntro; split; [done|by intros []]|iApply tail_vfacts_false]
        |iPureIntro; split; [done|by intros []]].
    - (* PSliceAt *)
      destruct Hmok as (Hc0 & He & Hcl & Hmok). subst c.
      iIntros "H". iApply (IH _ _ _ false); [done|done|]. cbn [pe_wp].
      iSplitR; [by iPureIntro|].
      iDestruct (pe_wp_flag_eq _ true with "H") as "H"; [by rewrite He|].
      iApply (pe_wp_mono with "[] H"). iIntros (lr pmr) "[[-> %Hc] [_ ([[%Hok %Hk] Gs] & R)]]".
      destruct (Hc I) as [-> _].
      iSplit; [done|]. iSplit; [iPureIntro; by exists (length y)|]. iFrame "Gs R".
      first [iSplit; [iPureIntro; split; [done|by intros []]|iApply tail_vfacts_false]
        |iPureIntro; split; [done|by intros []]].
  Qed.

  (** An evaluated root ([PELocal]) at the pair of the pointer [ptr_value l pm] (for [m]) or of
      its address [l] and the flag [aligned], as the evaluation of a place with the same value. *)
  Lemma pe_wp_local_tup E (m m': bool) l pm l' pm' (Φ: thin_ptr → ptr_meta → iProp Σ) :
    MLitV (ptr_value l pm) = MLitV (ptr_value l' pm') → (m' = true → m = true) →
    (m = true → m' = false → pm = PMThin) →
    Φ l' pm' -∗ pe_wp m' E (PELocal (pe_tres true m l pm)) Φ.
  Proof.
    iIntros (Hv Hm Ht) "H". cbn [pe_wp]. iApply wp_value. iExists l', pm'. iFrame "H".
    iPureIntro. have Hl := ptr_value_inj _ _ _ _ Hv. subst l'.
    destruct m, m'; simpl; [by injection Hv as ->| |by have := Hm eq_refl|done].
    by rewrite (Ht eq_refl eq_refl).
  Qed.

  (** The address of the hole from the evaluation of the root place [r] (e.g. [PEAt e], from
      the address [e]), for a path whose splits at [EndLength] are below a pointer
      ([pctx_mok K false]). *)
  Lemma wp_pctx_sexpr_b {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n k (G: iProp Σ) y (l: thin_ptr) (r: place_expr)
      (t b: bool) (Φ: val → iProp Σ) :
    (b → pe_kind (pctx_place K r) = MKThin) →
    ↑NllftG ⊆ E → pe_nonval r → pctx_mokb K false false →
    pe_wp false E r (λ l0 _, ⌜l0 = l⌝ ∗ pctx_sguards K n k G y l ∗ £(2 * k * pctx_dlev K) ∗ G ∗
      (G -∗ Φ (pe_tres t false (pctx_thin_ptr K n y l) PMThin))) -∗
    WP pe_eval t b (pctx_place K r) @ E {{ Φ }}.
  Proof.
    iIntros (Hb ? Hr Hm) "WP". iApply (wp_pe_eval_thin t b); [done|].
    iApply (pctx_sguards_pe_wp E K n k G y l r false (λ l', Φ (pe_tres t false l' PMThin)));
      [done|done|done|].
    rewrite andb_false_r. iApply (pe_wp_mono with "[] WP").
    iIntros (l0 pm0) "(-> & R)". iFrame "R". iPureIntro. split; [done|by intros []].
  Qed.

  Lemma wp_pctx_sexpr {𝔅 𝔄} E (K: pctx 𝔅 𝔄) n k (G: iProp Σ) y (l: thin_ptr) (r: place_expr)
      (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E → pe_nonval r → pctx_mokb K false false →
    pe_wp false E r (λ l0 _, ⌜l0 = l⌝ ∗ pctx_sguards K n k G y l ∗ £(2 * k * pctx_dlev K) ∗ G ∗
      (G -∗ Φ #(pctx_thin_ptr K n y l))) -∗
    WP pe_addr (pctx_place K r) @ E {{ Φ }}.
  Proof. iIntros (???) "WP". by iApply (wp_pctx_sexpr_b _ _ _ _ _ _ _ _ false false with "WP"). Qed.

  (** The shared view of an array is that of the slice of its elements. *)
  Lemma shr_view_array_slice {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄)
      (xs: ~~(arrayₛ n 𝔄)) d g tid l :
    shr_view κ (array_ty n ty) xs d g tid l ⊣⊢
      shr_view κ (slice_ty ty) (array_to_list xs) d g tid l.
  Proof.
    rewrite shr_view_sized /shr_view vbytes_grd_slice_array array_ty_shr_slice //.
  Qed.

  (** ** The static alignment of the hole *)

  (** The alignment of the root of a context that the alignment of its hole needs: none
      below a pointer step (its referent is aligned, [vptr_ok]). *)
  Definition pctx_ralign {𝔅 𝔄} (K: pctx 𝔅 𝔄) (l: thin_ptr) : Prop :=
    match K with
    | GPOwn _ _ _ | PUniq _ _ | PShr _ _ | PResUniq _ _ => True
    | _ => thin_ptr_aligned l (syn_align 𝔄)
    end.

  Lemma pctx_ralign_intro {𝔅 𝔄} (K: pctx 𝔅 𝔄) l :
    thin_ptr_aligned l (syn_align 𝔄) → pctx_ralign K l.
  Proof. by destruct K. Qed.

  (** The shared view of a place gives the shared view of the hole of [K] (and the guards
      of the pointers on the path), with one batch of later credits per pointer. The views
      of the nodes are [node_view]s: the slice steps split the views of the elements. The hole
      is aligned to the static alignment of its type if the root is ([pctx_ralign]). *)
  Lemma shr_pctx_view {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ (lt: lty 𝔅) y d g tid (l: thin_ptr) (G: iProp Σ) E :
    pctx_vin K y → pctx_feq K lt → pctx_sized K → pctx_ralign K l →
    (G &&{↑NllftG}&&> @[pctx_lft' K κ]) -∗ £(d * (g + 3)) -∗
    node_view κ (lty_fold (pctx_plug K lt)) y d g tid l ={E}=∗
      pctx_sguards K (lty_size lt) (g + 1) G y l ∗
      ⌜thin_ptr_aligned (pctx_thin_ptr K (lty_size lt) y l) (syn_align 𝔅)⌝ ∗
      ∃ dh, ⌜dh + pctx_dlev K ≤ d⌝ ∗
        node_view (pctx_slft K κ) (lty_fold lt) (pctx_get K y) dh g tid
          (pctx_thin_ptr K (lty_size lt) y l).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la Lay u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|
      𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄' κ' K IH|𝔅 𝔄s K IH r px|𝔅 𝔄s l' K IH px|
      𝔅 𝔄s w K IH|𝔅 𝔄s n' Hn ty K IH|𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in κ, y, d, l, lt |- *; simpl;
      intros Hin Hf HS Hal.
    - iIntros "_ _ #V !>". iSplit; [done|]. iSplit; [done|]. iExists d. iFrame "V". iPureIntro. lia.
    - destruct Hin as (_ & Hin & _).
      iIntros "#Gs £ #(Pt & Shr)".
      iPoseProof "Pt" as "[%Hvv _]". apply ty_vvalid_lm_valid in Hvv.
      iEval (rewrite /= hmap_app fields_ty_shr_app) in "Shr".
      iDestruct "Shr" as "[_ [Shr _]]".
      iApply (IH with "Gs £");
        [done|done|done|apply pctx_ralign_intro, thin_ptr_aligned_gfield; done|].
      iApply node_view_intro. iFrame "Shr".
      destruct u.
      + (* A struct with an unsized tail: a head field, or the tail. *)
        destruct la as [|lt' 𝔄la' la'].
        * by iApply (vbytes_grd_tstruct_tfield with "Pt").
        * (* The head field is sized: the struct has a value. *)
          iDestruct (vbytes_grd_tstruct_hfield_sized with "Pt") as %?; [done|].
          rewrite vbytes_grd_sized. by iApply (vbytes_grd_tstruct_hfield with "Pt").
      + (* The field is sized: its shared bytes have a valid range. *)
        iEval (rewrite vbytes_grd_sized) in "Pt".
        iDestruct (bytes_grd_struct_field _ _ _ _ _ (lty_fold (pctx_plug K lt)) with "Pt") as "Pt'".
        iDestruct (bytes_grd_valid with "Pt'") as %Hv. rewrite ty_bsize_eq in Hv.
        have ? : Sized 𝔄f := ptr_valid_range_Sized _ Hv.
        rewrite vbytes_grd_sized. done.
    - (* The sharing of an owned pointer is metadata-aware ([vbytes_shr]): its pointee may
         be unsized. *)
      iIntros "#Gs £ #(Pt & Shr)". destruct y as [[l' bs'] z].
      iEval (rewrite vbytes_grd_sized) in "Pt".
      iDestruct "Shr" as "(%Hvl' & #Vp & Shr)".
      destruct d as [|d']; [by iDestruct "Shr" as "[]"|].
      iDestruct (lc_weaken (1 + d' * (g + 3)) with "£") as "(£a & £)"; [lia|].
      iMod (lc_fupd_elim_later with "£a Shr") as "#Shr'".
      iDestruct "Shr'" as "[Pt' Shr']".
      iDestruct (vptr_ok_salign with "Vp") as %Hal'.
      iMod (IH κ lt z d' l' with "Gs £ []")
        as "[$ [$ (%dh & %Hdh & V)]]"; [done|done|done|by apply pctx_ralign_intro|..].
      { iApply node_view_intro. by iFrame "Pt' Shr'". }
      iModIntro. iSplit.
      + rewrite /ptr_sgrd. iExists (syn_pmeta z). iSplit; [iPureIntro; split; [apply syn_kind_pmeta|split; [done|by eapply ty_vvalid_pm_valid]]|].
        iSplit; [iPureIntro; by eapply ty_vvalid_vbsize|].
        iSplit; [iExact "Vp"|].
        iApply (ptr_vgrd_trans_r with "[] [Pt]");
          [|iApply (bytes_grd_box_gen _ _ _ ((l', bs'), z));
            [by eapply ty_vvalid_ptr_valid|by eapply ty_vvalid_pm_valid|done]].
        iApply (guards_transitive with "Gs"). iApply pctx_lft'_incl. by eapply pctx_vin_no_opened.
      + iExists dh. iFrame "V". iPureIntro. lia.
    - destruct (pctx_vin_sum_inv tyl i w K y Hin) as (z & Hy & Hin').
      simpl in Hy. subst y. rewrite psum_proj_or_pinj.
      iIntros "#Gs £ #(Pt & Shr)".
      iEval (rewrite vbytes_grd_sized) in "Pt".
      (* The payload is sized: its shared bytes have a valid range. *)
      iDestruct (bytes_grd_sum _ _ _ i (lty_fold (pctx_plug K lt)) with "Pt") as "[_ Pt']".
      iDestruct (bytes_grd_valid with "Pt'") as %Hv. rewrite ty_bsize_eq in Hv.
      have ? : Sized (𝔄l !!ₗ i) := ptr_valid_range_Sized _ Hv.
      rewrite enum_shr_pinj hlookup_hlist_set.
      iApply (IH with "Gs £");
        [done|done|done|by apply pctx_ralign_intro, thin_ptr_aligned_enum_payload|].
      iApply node_view_intro. iFrame "Shr".
      rewrite vbytes_grd_sized.
      by iDestruct (bytes_grd_sum _ _ _ i (lty_fold (pctx_plug K lt)) with "Pt") as "[_ $]".
    - iIntros "#Gs £ #(Pt & Shr)". destruct y as [[[[[l' z] ξi] d'] g'] idx].
      iEval (rewrite vbytes_grd_sized) in "Pt".
      iDestruct "Shr" as "(%Hvl' & #Vp & %Hle & Pt' & _ & Shr0)".
      have [Hl' Hpv] : ptr_valid l' ∧ pm_valid (syn_pmeta z).
      { have := ptr_val_vvalid _ _ _ Hvl'. rewrite /ptr_val. case_decide; [|done].
        destruct (syn_pmeta z); [done|..]; by case_decide. }
      iDestruct (lc_weaken (1 + d' * (g + 3)) with "£") as "(£a & £)"; [nia|].
      iMod (lc_fupd_elim_later with "£a Shr0") as "#Shr1".
      iDestruct (vptr_ok_salign with "Vp") as %Hal'.
      iMod (IH (κ ⊓ κ') lt z d' l' with "Gs £ []") as "[$ [$ (%dh & %Hdh & V)]]";
        [done|done|done|by apply pctx_ralign_intro|..].
      { iApply node_view_intro. rewrite /shr_view. iFrame "Pt' Shr1". }
      iModIntro. iSplit.
      + rewrite /ptr_sgrd. iExists (syn_pmeta z). iSplit; [iPureIntro; split; [apply syn_kind_pmeta|by split]|].
        iSplit; [iPureIntro; by eapply ty_vvalid_vbsize|].
        iSplit; [iExact "Vp"|].
        iApply (ptr_vgrd_trans_r with "[] [Pt]");
          [|by iApply bytes_grd_uniq_bor_gen].
        iApply (guards_transitive with "Gs"). iApply llftl_incl_trans; [iApply pctx_lft'_incl; by eapply pctx_vin_no_opened|].
        iApply llftl_intersect_incl_l.
      + iExists dh. iFrame "V". iPureIntro. lia.
    - iIntros "#Gs £ #(Pt & [_ Own0])". destruct y as [l' z].
      iEval (rewrite vbytes_grd_sized) in "Pt".
      destruct d as [|d0]; [by iMod "Own0" as "[]"|].
      iDestruct (lc_weaken (1 + ((g + 1) + d0 * (g + 3))) with "£") as "(£o & £g & £)";
        [simpl; nia|].
      iMod (lc_fupd_elim_later with "£o Own0") as "#Own".
      iDestruct (shr_ty_gho_vvalid with "Own") as %Hvl'.
      iDestruct (shr_ty_gho_vptr_ok with "Own") as "#Vp".
      iDestruct (shr_bor_gho_view with "Own") as "[%Hd Own']".
      iMod (lc_fupd_elim_laterN with "£g Own'") as "#V".
      iAssert (G &&{↑NllftG}&&> @[pctx_lft' K κ'])%I as "#Gs'".
      { iApply (guards_transitive with "Gs"). iApply pctx_lft'_mono.
        unfold meet, llft_intersect. set_solver. }
      iDestruct (vptr_ok_salign with "Vp") as %Hal'.
      iMod (IH κ' lt z d0 l' with "Gs' £ []") as "[$ [$ (%dh & %Hdh & V')]]";
        [done|done|done|by apply pctx_ralign_intro|by iApply node_view_intro|].
      have [Hl' Hpv] : ptr_valid l' ∧ pm_valid (syn_pmeta z).
      { have := ptr_val_vvalid _ _ _ Hvl'. rewrite /ptr_val. case_decide; [|done].
        destruct (syn_pmeta z); [done|..]; by case_decide. }
      iModIntro. iSplit.
      + rewrite /ptr_sgrd. iExists (syn_pmeta z). iSplit; [iPureIntro; split; [apply syn_kind_pmeta|by split]|].
        iSplit; [iPureIntro; by eapply ty_vvalid_vbsize|].
        iSplit; [iExact "Vp"|].
        iApply (ptr_vgrd_trans_r with "[] [Pt]"); [|by iApply (bytes_grd_at_thin_ptr_gen _ _ _ (l', z))].
        iApply (guards_transitive with "Gs"). iApply llftl_incl_trans;
          [iApply pctx_lft'_incl; by eapply pctx_vin_no_opened|]. iApply llftl_intersect_incl_l.
      + iExists dh. iFrame "V'". iPureIntro. lia.
    - iIntros "#Gs £ #(Pt & Shr)". destruct y as [[[[[l' z] ξi] d'] g'] idx].
      destruct HS as [Hs HS]. have ? : Sized 𝔄' := Hs.
      iEval (rewrite vbytes_grd_sized) in "Pt".
      iDestruct "Shr" as "(%Hvl' & #Vp & %Hle & Pt' & _ & Shr0)".
      have Hvb := ty_vvalid_vbsize _ _ _ Hvl'. rewrite ty_vvalid_sized in Hvl'.
      iDestruct (lc_weaken (1 + d' * (g + 3)) with "£") as "(£a & £)"; [nia|].
      iMod (lc_fupd_elim_later with "£a Shr0") as "#Shr1".
      iDestruct (vptr_ok_salign with "Vp") as %Hal'.
      iMod (IH (κ ⊓ κ') lt z d' l' with "Gs £ []") as "[$ [$ (%dh & %Hdh & V)]]";
        [done|done|done|by apply pctx_ralign_intro|..].
      { iApply node_view_intro. rewrite /shr_view vbytes_grd_sized. iFrame "Pt' Shr1". }
      iModIntro. iSplit.
      + rewrite /ptr_sgrd. iExists (syn_pmeta z). iSplit; [iPureIntro; split; [apply syn_kind_pmeta|split; [done|by rewrite syn_pmeta_sized]]|].
        iSplit; [done|].
        iSplit; [iExact "Vp"|].
        iApply (ptr_vgrd_trans_r with "[] [Pt]");
          [|iApply bytes_grd_uniq_bor_gen; [by eapply ptr_valid_range_valid|by rewrite syn_pmeta_sized|done]].
        iApply (guards_transitive with "Gs"). iApply llftl_incl_trans; [iApply pctx_lft'_incl; by eapply pctx_vin_no_opened|].
        iApply llftl_intersect_incl_l.
      + iExists dh. iFrame "V". iPureIntro. lia.
    - (* The left part of a split slice: the views of its elements. *)
      destruct Hin as (Hok & Hk & Hin & _). destruct Hf as [Hfr Hf].
      iIntros "#Gs £ #V".
      iMod (IH with "Gs £ []") as "[Gs2 R]"; [done|done|done|by apply pctx_ralign_intro| |].
      { iIntros "!>" (ty' Hty Hs). iDestruct ("V" $! ty' with "[//] [//]") as "V'".
        rewrite (slice_view_take_drop _ _ y (px_len px (length y))) //. by iDestruct "V'" as "[$ _]". }
      iModIntro. by iFrame "Gs2 R".
    - (* The right part of a split slice. *)
      destruct Hin as (Hok & Hk & _ & Hin). destruct Hf as [Hfl Hf].
      iIntros "#Gs £ #V".
      iMod (IH with "Gs £ []") as "[Gs2 R]";
        [done|done|done|by apply pctx_ralign_intro, thin_ptr_aligned_slice_shift| |].
      { iIntros "!>" (ty' Hty Hs). iDestruct ("V" $! ty' with "[%] [//]") as "V'".
        { by rewrite Hfl. }
        rewrite (slice_view_take_drop _ _ y (px_len px (length y))) //. by iDestruct "V'" as "[_ $]". }
      iModIntro. by iFrame "Gs2 R".
    - (* The element of a slice of one element. *)
      destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs. destruct Hin as [Hlen Hin].
      iIntros "#Gs £ #V".
      iDestruct ("V" $! (lty_fold (pctx_plug K lt)) with "[//] [//]") as "V'".
      iMod (IH with "Gs £ []") as "[Gs2 R]";
        [done|done|done|apply pctx_ralign_intro; by rewrite -syn_align_slice| |].
      { rewrite node_view_sized. destruct y as [|y0 [|]]; try done.
        rewrite /slice_view /=. iDestruct "V'" as "[V' _]".
        by rewrite shift_thin_ptr_0_nat. }
      iModIntro. by iFrame "Gs2 R".
    - (* The slice place of an array: the views of its elements. *)
      destruct Hf as [Hfs Hf].
      iIntros "#Gs £ #V".
      iMod (IH with "Gs £ []") as "[Gs2 R]"; [done|done|done| | |].
      { apply pctx_ralign_intro. rewrite syn_align_array in Hal.
        destruct (syn_align_slice_or 𝔄s) as [Hs| ->]; [|apply thin_ptr_aligned_1].
        have ? : Sized 𝔄s := Hs. by rewrite syn_align_slice. }
      { iIntros "!>" (ty' Hty Hs). have ? : Sized 𝔄s := Hs.
        iApply slice_view_of_shr_view. rewrite -Hty Hfs -shr_view_array_slice. done. }
      iModIntro. by iFrame "Gs2 R".
    - (* The valid field of a union: the guard of its bytes and its sharing predicate
         ([design_docs/unions.md], U-9). *)
      destruct (pctx_vin_union_inv tyl os i w K y Hin) as (z & Hz & Hin').
      rewrite /union_get Hz /=.
      iIntros "#Gs £ #(Pt & Shr)".
      iEval (rewrite vbytes_grd_sized) in "Pt".
      iDestruct (bytes_grd_union _ _ _ i (lty_fold (pctx_plug K lt)) _ z with "Pt") as "Pt'";
        [done|].
      iDestruct (bytes_grd_valid with "Pt'") as %Hv. rewrite ty_bsize_eq in Hv.
      have ? : Sized (𝔄l !!ₗ i) := ptr_valid_range_Sized _ Hv.
      iDestruct (union_ty_shr_lookup _ _ i with "Shr") as "Shr'".
      rewrite Hz /= uftys_hlookup hmap_hlookup hlookup_hlist_set /=.
      iApply (IH with "Gs £");
        [done|done|done|by apply pctx_ralign_intro, thin_ptr_aligned_union_field|].
      iApply node_view_intro. iFrame "Shr'".
      by rewrite vbytes_grd_sized.
    - done.
    - (* A part seen as an array: the views of its elements give the view of the array. *)
      destruct Hin as (Hk & Hnz & Hlen & Hin). destruct Hf as [Hfa Hf]. destruct HS as [Hs HS].
      have ? : Sized Aa := Hs.
      iIntros "#Gs £ #V".
      iMod (IH with "Gs £ []") as "[Gs2 R]";
        [done|done|done|apply pctx_ralign_intro; by rewrite syn_align_array -syn_align_slice| |].
      { rewrite Hfa node_view_sized. iApply shr_view_array_of_elems; [done|done|].
        rewrite array_to_list_parray parray_to_list_set //. by iApply "V". }
      iModIntro. by iFrame "Gs2 R".
    - (* The focused element of a slice: the view of that element. *)
      destruct HS as [Hs HS]. have ? : Sized 𝔄s := Hs. destruct Hin as (Hok & Hk & _ & Hin).
      destruct Hf as [Hfx Hf].
      iIntros "#Gs £ #V".
      iDestruct ("V" $! (lty_fold (pctx_plug K lt)) with "[%] [//]") as "V'"; [by rewrite Hfx|].
      iMod (IH with "Gs £ []") as "[Gs2 R]";
        [done|done|done|apply pctx_ralign_intro; rewrite -syn_align_slice; by apply thin_ptr_aligned_slice_shift| |].
      { rewrite node_view_sized /slice_view. iApply (big_sepL_lookup with "V'"). by apply nth_lookup_lt. }
      iModIntro. by iFrame "Gs2 R".
  Qed.
End pctx_shr.


(** * The address of the hole below a shared reference *)

(** The place of the referent of the pointer value of [e] (of the kind of [𝔄]). *)
Notation ptr_root_place 𝔄 e := (PEPtr 𝔄 (PEVal e)).

Section pshr_addr.
  Context `{!typeG Σ}.

  (** The later credits for the address of a hole below a shared reference, in a place of
      depth at most [D] (each pointer on the path decreases the depth): [3 * D + 5] for the
      access to the reference and its view (phase 1, [wp_pshr_open_val]), and as many for each
      of the at most [D] pointers below it (phase 2, [wp_pshr_hole]: [D + 3] for the view of
      its pointee, [2 * (D + 1)] for its guarded load). With [4 * (D + 1)] more (for a guarded
      typed load of a [Copy] leaf), they are the credits of one program step. *)
  Definition pshr_cred (D: nat) : nat := (D + 1) * (3 * D + 5).

  Lemma pshr_cred_step D : pshr_cred D + 4 * (D + 1) ≤ advance_credits D.
  Proof. rewrite /pshr_cred /advance_credits. destruct D; [lia|nia]. Qed.

  (** The referent of a shared reference has the metadata of its value. *)
  Lemma pctx_mok_shr_of_wf {𝔅 𝔄 ℭ} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κ (K2: pctx ℭ 𝔅) (lt: lty ℭ) :
    lty_wf (pctx_plug K (ShrLty (pctx_plug K2 lt) κ)) → pctx_mok K2 true.
  Proof. intros H. eapply pctx_mok_of_wfg; [exact (lty_wf_shr_inner K κ K2 lt H)|done|done]. Qed.

  (** Phase 2: the address of the hole of [K2] below a shared reference whose referent is
      at [y.1], the referent of the evaluation of the root place [r] ([c]: with the metadata
      of the value of the referent), from the shared view of the referent (given once [r] has
      been evaluated): the guarded loads of the pointers on the path. *)
  Lemma wp_pshr_hole_gen {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') `{!PctxSized K2} (lt: lty 𝔅) (y: ~~ (at_thin_ptrₛ 𝔄')) D tid
      (r: place_expr) (c: bool) (G: iProp Σ) (t b: bool) (Φ: val → iProp Σ) :
    (b → pe_kind (pctx_place K2 r) = MKThin) → pe_nonval r →
    ↑NllftG ⊆ E → pctx_mok K2 c →
    (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗
    pe_wp (pctx_mflag K2 false && c) E r (λ l0 pm0,
      ⌜l0 = y.1 ∧ (c → pm0 = syn_pmeta y.2 ∧ pm_valid pm0)⌝ ∗ tail_vfacts c y.2 y.1 ∗
      ∃ dh, ⌜dh ≤ D⌝ ∗ ⌜pctx_vin K2 y.2 ∧ pctx_feq K2 lt ∧ pctx_ralign K2 y.1⌝ ∗ G ∗
      £(D * (3 * D + 5)) ∗
      node_view κ (lty_fold (pctx_plug K2 lt)) y.2 dh D tid y.1 ∗
      (∀ dh', ⌜dh' + pctx_dlev K2 ≤ dh ∧
          thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) (syn_align 𝔅)⌝ -∗ G -∗
        node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 y.2) dh' D tid
          (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) -∗
        Φ (pe_tres t false (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) PMThin))) -∗
    WP pe_eval t b (pctx_place K2 r) @ E {{ Φ }}.
  Proof.
    iIntros (Hb Hr ? Hm) "#Gs WP".
    iApply (wp_pe_eval_thin t b); [done|].
    iApply (pctx_sguards_pe_wp E K2 (lty_size lt) (D + 1) G y.2 y.1 r c (λ l', Φ (pe_tres t false l' PMThin)));
      [done|done|by apply pctx_mokb_flag|].
    iApply pe_wp_fupd. iApply (pe_wp_mono with "[] WP").
    iIntros (l0 pm0) "(%Hl0 & #T & %dh & %Hdh & (%Hin & %Hfe & %Hra) & G & £ & #V & HΦ)".
    iDestruct (lc_weaken (dh * (D + 3) + 2 * (D + 1) * D) with "£") as "[£v £s]"; [nia|].
    iMod (shr_pctx_view K2 κ lt y.2 dh D tid y.1 G with "Gs £v V")
      as "[#Gs2 [%Hal (%dh' & %Hdh' & #Vh)]]"; [done|done|done|done|].
    iModIntro. iSplit; [done|]. iFrame "T Gs2 G". iSplitL "£s".
    { iApply (lc_weaken with "£s"). nia. }
    iIntros "G". iApply ("HΦ" with "[%] G Vh"). split; [lia|done].
  Qed.

  (** The same at the dereference of the pointer value of [e] (of kind [k], with the
      obligation of the dereference of layout [ols], [pe_dokm]). *)
  Lemma wp_pshr_hole {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') `{!PctxSized K2} (lt: lty 𝔅) (y: ~~ (at_thin_ptrₛ 𝔄')) D tid
      k ols (e: expr) (c: bool) (G: iProp Σ) (t b: bool) (Φ: val → iProp Σ) :
    (b → pe_kind (pctx_place K2 (PEDeref k ols (PEVal e))) = MKThin) →
    ↑NllftG ⊆ E → pctx_mok K2 c →
    (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗
    WP e @ E {{ v, (∃ pm, ⌜v = MLitV (ptr_value y.1 pm) ∧ pm_kind pm = k ∧
        (c → pm = syn_pmeta y.2 ∧ pm_valid pm)⌝ ∗ pe_dokm E k ols y.1 pm) ∗ tail_vfacts c y.2 y.1 ∗
      ∃ dh, ⌜dh ≤ D⌝ ∗ ⌜pctx_vin K2 y.2 ∧ pctx_feq K2 lt ∧ pctx_ralign K2 y.1⌝ ∗ G ∗
      £(D * (3 * D + 5)) ∗
      node_view κ (lty_fold (pctx_plug K2 lt)) y.2 dh D tid y.1 ∗
      (∀ dh', ⌜dh' + pctx_dlev K2 ≤ dh ∧
          thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) (syn_align 𝔅)⌝ -∗ G -∗
        node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 y.2) dh' D tid
          (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) -∗
        Φ (pe_tres t false (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) PMThin)) }} -∗
    WP pe_eval t b (pctx_place K2 (PEDeref k ols (PEVal e))) @ E {{ Φ }}.
  Proof.
    iIntros (Hb ? Hm) "#Gs WP".
    iApply (wp_pshr_hole_gen E κ K2 lt y D tid _ c G t b with "Gs"); [done|done|done|done|].
    cbn [pe_wp]. iApply (wp_wand with "WP").
    iIntros (v) "((%pm & (%Hv & %Hk & %Hpm) & Dok) & HR)".
    iExists y.1, pm. iSplit; [done|]. iApply (pe_dokm_intro with "Dok"). iFrame "HR". done.
  Qed.

  (** The root of the place is the shared reference (the value [v]: a fat pointer if the
      referent is a slice), the pointer value of [e] (of kind [k], with the obligation of the
      dereference of layout [ols], from the alignment and the vtables of the reference; [c]: of
      its metadata). The view of the referent may be changed to [lt''], of the same folded
      type, if the referent is of its variants (e.g. after reading the discriminant of a
      sum). *)
  Lemma wp_pshr_open_root_gen {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') `{!PctxSized K2} (lt: lty 𝔅) (lt'': lty 𝔄')
      (x: ~~ (at_thin_ptrₛ 𝔄')) D tid
      (v: val) (r: place_expr) (c: bool) (G: iProp Σ) (t b: bool) (Φ: val → iProp Σ) :
    (b → pe_kind (pctx_place K2 r) = MKThin) → pe_nonval r →
    ↑NllftG ⊆ E → lty_fold lt'' = lty_fold (pctx_plug K2 lt) →
    (lty_vin (pctx_plug K2 lt) x.2 → lty_vin lt'' x.2) → pctx_mok K2 c →
    (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗ G -∗ £(pshr_cred D) -∗
    (⌜v = MLitV (ptr_value x.1 (syn_pmeta x.2))⌝ -∗ ⌜lm_tvalid (syn_meta 𝔄')⌝ -∗
      vptr_ok x.1 x.2 -∗ pe_wp (pctx_mflag K2 false && c) E r (λ l0 pm0,
        ⌜l0 = x.1 ∧ (c → pm0 = syn_pmeta x.2)⌝)) -∗
    vroot_own (ShrLty (pctx_plug K2 lt) κ) (inl (PlaceIn x)) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗
      ⌜pctx_vin K2 x.2 ∧ lty_vin lt (pctx_get K2 x.2) ∧ pctx_feq K2 lt ∧
        thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) x.2 x.1) (syn_align 𝔅)⌝ -∗ G -∗
      vroot_own (ShrLty lt'' κ) (inl (PlaceIn x)) D tid v -∗
      node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 x.2) dh D tid
        (pctx_thin_ptr K2 (lty_size lt) x.2 x.1) -∗
      Φ (pe_tres t false (pctx_thin_ptr K2 (lty_size lt) x.2 x.1) PMThin)) -∗
    WP pe_eval t b (pctx_place K2 r) @ E {{ Φ }}.
  Proof.
    iIntros (Hb Hr ? Hfold Hv Hm) "#Gs G £ WPe Own HΦ".
    iDestruct "Own" as (d g Hle) "[Leaf %Hvin]".
    iDestruct "Leaf" as (x' ->) "[%Hrep #Gho]".
    destruct Hrep as (w & -> & Hw). have Hw0 := Hw.
    rewrite -ty_val_eq in Hw. apply syn_val_at_thin_ptr_gen in Hw as (-> & _ & Hpv).
    simpl in Hvin. have Hvin0 := Hvin. apply lty_vin_plug in Hvin as (Hvin2 & Hvin & Hfe).
    iDestruct (shr_ty_gho_vptr_ok with "Gho") as "#Vp".
    iDestruct (vptr_ok_salign with "Vp") as %Hal0.
    iDestruct (shr_bor_gho_view with "Gho") as "[%Hd V0]".
    iDestruct (lc_weaken ((g + 1) + (D * (3 * D + 5))) with "£") as "[£g £]";
      [rewrite /pshr_cred; nia|].
    iMod (lc_fupd_elim_laterN with "£g V0") as "#V".
    iDestruct (shr_view_depth_mono _ _ _ _ _ (pred d) D with "V") as "#V'"; [lia|lia|].
    iAssert ⌜lm_tvalid (syn_meta 𝔄') ∧ ptr_valid_range x.1 (syn_vbsize x.2)⌝%I as %[Htv Hvb].
    { iPoseProof "V" as "[Pt _]". iDestruct (vbytes_grd_valid with "Pt") as %Hvv.
      iPureIntro. split; [by eapply lm_valid_tvalid, ty_vvalid_lm_valid|by eapply ty_vvalid_vbsize]. }
    iApply (wp_pshr_hole_gen E κ K2 lt x D tid r c _ t b with "Gs"); [done|done|done|done|].
    iApply (pe_wp_mono with "[-WPe] (WPe [//] [//] Vp)"). iIntros (l0 pm0 [-> Hpm]).
    iSplit; [iPureIntro; split; [done|]; intros Hc; rewrite (Hpm Hc) //|].
    iSplit; [by iApply (tail_vfacts_intro with "Vp")|].
    iExists (pred d). iFrame "G £". iSplit; [iPureIntro; lia|].
    iSplit; [iPureIntro; split_and!; [done|done|by apply pctx_ralign_intro]|].
    iSplit; [by iApply node_view_intro|].
    iIntros (dh' [Hdh' Hal']) "G Vh". iApply ("HΦ" with "[%] [%] G [] Vh"); [lia|by split_and!|].
    iExists d, g. iSplit; [done|]. iSplit; [|iPureIntro; simpl; by apply Hv].
    rewrite /= Hfold. iExists x. iSplit; [done|]. iSplit; [|done].
    iPureIntro. eexists. by split.
  Qed.

  (** The same, with the pointer value [v] itself computed by [e] ([pctx_mok K2 true]: from
      the well-formedness of the place). *)
  Lemma wp_pshr_open_root {𝔅 𝔄'} E κ (K2: pctx 𝔅 𝔄') `{!PctxSized K2} (lt: lty 𝔅) (lt'': lty 𝔄')
      (x: ~~ (at_thin_ptrₛ 𝔄')) D tid
      (v: val) (e: expr) (G: iProp Σ) (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E → lty_fold lt'' = lty_fold (pctx_plug K2 lt) →
    (lty_vin (pctx_plug K2 lt) x.2 → lty_vin lt'' x.2) → pctx_mok K2 true →
    (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗ G -∗ £(pshr_cred D) -∗
    WP e @ E {{ w, ⌜w = v⌝ }} -∗
    vroot_own (ShrLty (pctx_plug K2 lt) κ) (inl (PlaceIn x)) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗
      ⌜pctx_vin K2 x.2 ∧ lty_vin lt (pctx_get K2 x.2) ∧ pctx_feq K2 lt ∧
        thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) x.2 x.1) (syn_align 𝔅)⌝ -∗ G -∗
      vroot_own (ShrLty lt'' κ) (inl (PlaceIn x)) D tid v -∗
      node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 x.2) dh D tid
        (pctx_thin_ptr K2 (lty_size lt) x.2 x.1) -∗
      Φ #(pctx_thin_ptr K2 (lty_size lt) x.2 x.1)) -∗
    WP pe_addr (pctx_place K2 (ptr_root_place 𝔄' e)) @ E {{ Φ }}.
  Proof.
    iIntros (?? Hv Hm) "Gs G £ WPe Own HΦ".
    iApply (wp_pshr_open_root_gen _ κ K2 lt lt'' x D tid v (ptr_root_place 𝔄' e) true G false false
      with "Gs G £ [WPe] Own HΦ"); [done|done|done|done|done|done|].
    iIntros (-> Htv) "#Vp". cbn [pe_wp]. iApply (wp_wand with "WPe"). iIntros (?) "->".
    iExists x.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
    iSplit; [by iApply (vptr_ok_dok with "Vp")|done].
  Qed.

  (** The same at a backend [bk]. *)
  Lemma bkfrz_at_thin_ptr_gen {𝔄} bk (ty: type (at_thin_ptrₛ 𝔄)) x l fbs :
    bkfrz bk ty l x fbs ⊣⊢ ∃ bs, ⌜fbs = inr <$> bs⌝ ∗ ptr_vcell_atb bk l x.1 (syn_pmeta x.2) bs.
  Proof.
    rewrite bkfrz_g. iSplit.
    - iIntros "[B G]". iDestruct (bytes_frz_g_fval with "G") as %[fv Hfv].
      rewrite ty_fval_nocell in Hfv; [|done]. apply fmap_Some in Hfv as (v & Hv & _).
      rewrite (bytes_frz_g_plain _ _ _ v) //. iDestruct "G" as %(Hfbs & Hb & Hal).
      rewrite ty_bytes_syn syn_bytes_at_thin_ptr_gen in Hb. rewrite ty_align_ptr in Hal.
      iExists _. iSplit; [done|]. rewrite ptr_vcell_atb_eq bkmt_b /bkbytes -Hfbs. by iFrame.
    - iIntros "(%bs & -> & C)". rewrite ptr_vcell_atb_eq bkmt_b /bkbytes.
      iDestruct "C" as "(B & %Hpv & %Hal)". iFrame "B".
      have Hb' : ty_bytes ty x bs by rewrite ty_bytes_syn syn_bytes_at_thin_ptr_gen.
      destruct Hb' as (v & Hv & Hd). rewrite (bytes_frz_g_plain _ _ _ v) // fb_erase_plain.
      iPureIntro. split_and!; [done|by exists v|by rewrite ty_align_ptr].
  Qed.

  (** [ea] evaluates the address of the hole of [K1] from the root pointer [e], with the
      pointer cells at their bytes (as [wp_pctx_vbptrs] for [pctx_vexpr K1 e]). *)
  Definition pctx_vbspec {𝔅 𝔄} (K1: pctx 𝔅 𝔄) (e ea: expr) : Prop :=
    ∀ E n (G: iProp Σ) x bss (R: iProp Σ), ↑naN ⊆ E → pctx_mok K1 false →
      WP e @ E {{ v, ⌜v = MLitV (ptr_value (pctx_vrloc K1 n x) (pctx_vrmeta K1 x))⌝ ∗ R ∗ G }} -∗
      pctx_vbptrs K1 n x bss -∗
      WP ea @ E {{ v, ⌜v = #(pctx_vloc K1 n x)⌝ ∗ R ∗ G ∗ pctx_vbptrs K1 n x bss }}.

  (** The same at the address of the hole of an owned path [K] below a box of a sized pointee
      (an oplace program: the root at the address of the box, [PEAt]). *)
  Lemma pctx_vbspec_own_at {𝔅 𝔄} `{!Sized 𝔄} (b: bool) n' (K: pctx 𝔅 𝔄) e :
    pctx_vbspec (GPOwn b n' K) e (pctx_expr K e).
  Proof.
    iIntros (E n G x bss R HE Hmok) "WP (%Hv & #Vp & P)". cbn [pctx_mokb] in Hmok.
    rewrite /pctx_vloc /=. iApply wp_pe_addr.
    iApply (pctx_bptrs_pe_wp _ K n x.2 x.1.1 bss _ false true (R ∗ G)%I with "[WP] P");
      [done|by intros []|done|done|..].
    - cbn [pe_wp]. iApply (wp_wand with "WP"). iIntros (v) "(-> & R & G)".
      iExists x.1.1, (syn_pmeta x.2).
      iSplit; [iPureIntro; split; [done|rewrite syn_kind_pmeta; apply syn_kind_sized, sized]|].
      iSplit; [iPureIntro; split; [done|intros _; split; [done|intros _; clear -Hv; naive_solver]]|].
      iSplitR; [iApply (tail_vfacts_intro with "Vp"); exact (proj1 Hv)|]. iFrame.
    - iIntros (pm _) "[R G] P". by iFrame "∗#%".
  Qed.

  (** Phase 1: the shared reference is at the hole of [K1] (whose first step is the root
      pointer), whose cell is at the address evaluated by [ea] ([pctx_vbspec]): the access to
      the leaf, the typed load of the pointer (its value: a fat pointer
      for a slice referent) from the bytes of the leaf (in [Owned] or [Uniq] mode), and a copy of
      its persistent ownership predicate, whose shared view is given; the access is closed again,
      with the view [lt''] of the referent. *)
  Lemma wp_pshr_open_val_gen {𝔄 𝔄'} E (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) `{!PctxNoShr K1} `{!PctxVRoot K1} κ
      (lt2 lt'': lty 𝔄') x₀ ζm D tid (v: val) (e ea: expr)
      (G: iProp Σ) (Ψ: val → iProp Σ) :
    pctx_vbspec K1 e ea → Timeless G → lazyE ⊆ E → lty_fold lt'' = lty_fold lt2 →
    let lt1 := ShrLty lt2 κ in
    let lt1' := ShrLty lt'' κ in
    let y := pctx_get K1 x₀ in
    lty_wf (pctx_plug K1 lt1) →
    (lty_vin lt2 y.2 → lty_vin lt'' y.2) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[pctx_lft K1]) -∗
    G -∗ £(pshr_cred D) -∗ ⧖D -∗ WP e @ E {{ w, ⌜w = v⌝ }} -∗
    vroot_own (pctx_plug K1 lt1) (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗ ⌜pctx_in K1 x₀ ∧ lty_vin lt2 y.2⌝ -∗ vptr_ok y.1 y.2 -∗ G -∗
      vroot_own (pctx_plug K1 lt1') (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
      £(D * (3 * D + 5)) -∗
      shr_view κ (lty_fold lt2) y.2 dh D tid y.1 -∗
      Ψ (MLitV (ptr_value y.1 (syn_pmeta y.2)))) -∗
    WP Load Na1Ord (ptr_mty (syn_kind 𝔄')) ea @ E {{ Ψ }}.
  Proof.
    iIntros (Hea ? HE Hfold lt1 lt1' y Hwf Hv) "#LFT #PROPH #UNIQ #Gu G £ #⧖ WPe Own HΨ".
    have Hdl: 1 ≤ pctx_dlev K1 by apply pctx_vroot_dlev.
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    have ?: ↑Nllft ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|done]. }
    set T := lty_fold lt2.
    iDestruct (lc_weaken (pctx_vacc_cred K1 D + (pshr_cred D - pctx_vacc_cred K1 D)) with "£")
      as "[£a £]"; [have := pctx_vacc_cred_le K1 D; rewrite /pshr_cred; nia|].
    (* Access the shared reference. *)
    iMod (vroot_bacc K1 lt1 with "LFT PROPH UNIQ Gu G £a Own")
      as (G' dh1 gh1 tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & _ & #BK) & H & P & #UI & Cl)"; [done|done|by rewrite prfn_pmeta_inl|solve_lshape|].
    destruct Hdh as (Hdh1 & Hgh1 & Hin1).
    set lK := pctx_vloc K1 (lty_size lt1) x₀.
    iAssert (G' &&{↑NllftG}&&> @[pctx_lft K1])%I as "#G'u".
    { iApply (guards_transitive with "G'G Gu"). }
    have Hrest: (D + 1) + ((D + 1) +
      (D * (3 * D + 5))) ≤ pshr_cred D - pctx_vacc_cred K1 D.
    { have := pctx_vacc_cred_le K1 D. rewrite /pshr_cred. nia. }
    iDestruct (lc_weaken _ Hrest with "£") as "(£m & £g & £r)".
    (* The address of the leaf. *)
    wp_bind ea.
    iApply (wp_wand with "[P G' WPe]").
    { iApply (Hea E (lty_size lt1) G' x₀ bss True%I with "[G' WPe] P"); [solve_ndisj|by eapply pctx_mok_of_wf|].
      iApply (wp_wand with "WPe"). iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    (* The pointer, and the (persistent) ownership of the shared reference; the closed
       access. *)
    iAssert (WP Load Na1Ord (ptr_mty (syn_kind 𝔄')) #lK @ E {{ v,
      ⌜v = MLitV (ptr_value y.1 (syn_pmeta y.2))⌝ ∗ G ∗
      vroot_own (pctx_plug K1 lt1') (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid
        (MLitV (ptr_value (pctx_vrloc K1 (lty_size lt1) x₀) (pctx_vrmeta K1 x₀))) ∗
      ⌜lty_vin lt2 y.2⌝ ∗ (shr_ty κ T).(ty_gho_own) y dh1 gh1 tid }})%I
      with "[H Cl P G' £m]" as "WPr".
    { iApply wp_fupd. destruct (pctx_uend K1) as [κ1|] eqn:Hu.
      - iEval (rewrite (pctx_kind_uniq K1 κ1) //) in "H".
        iEval (rewrite /hole_bown) in "H".
        iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K1 κ1) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
        iDestruct "H" as "[H %Hvin]". iDestruct "H" as (? idx -> _) "Body".
        iMod (fractional.frac_split_guard_in_half NllftG G' G' with "G' []")
          as (γ2) "[A [B [#Gh2 #Back2]]]"; [done|iApply guards_refl|].
        iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ1])%I as "#Aκ".
        { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
          by iApply pctx_lft_uend. }
        iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft (shr_ty κ T)])%I as "#Aty".
        { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "G'u").
          by iApply (pctx_lft_uincl_fold K1 _ lt1 with "UI"). }
        iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [done|].
        iDestruct (lc_weaken 1 with "£m") as "£1"; [lia|].
        iMod (lc_fupd_elim_later with "£1 Pl") as "Pl".
        iMod (uniq_payload_run with "Aty B Pl") as "(B & #⧖' & #Gho1 & Pt1)"; [done|].
        iEval (rewrite rbytes_sized cbytes_at_thin_ptr_gen) in "Pt1".
        iApply (wp_wand with "[Pt1]"); [iApply (wp_ptr_vload _ _ _ _ y.2 True%I with "[] Pt1"); iApply wp_value; by iSplit|].
        iIntros (w) "(-> & _ & Pt1)".
        iSpecialize ("CloseB" $! y dh1 gh1 with "[//] [Pt1] ⧗1").
        { iNext. iFrame "⧖' Gho1". by rewrite rbytes_sized cbytes_at_thin_ptr_gen. }
        iMod (fupd_mask_mono with "CloseB") as "[Body A]"; [done|].
        iMod (fupd_mask_mono with "(Back2 A B)") as "G'"; [done|].
        iMod ("Cl" $! lt1' (inl (PlaceIn y)) dh1 gh1 D [] 1%Qp True%I None tπh
          with "[//] [%] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Body]") as "(Own & G & _)".
        { by rewrite /= Hfold. }
        { intros ??. apply prfn_rsv_in. }
        { done. }
        { apply lty_rok_in. }
        { lia. }
        { done. }
        { by intros _. }
        { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iSplit; [|iPureIntro; by apply Hv].
          rewrite /= Hfold. iExists y, idx. iFrame. iPureIntro. split; [done|]. by rewrite syn_pmeta_sized. }
        iModIntro. iSplit; [done|]. by iFrame "G Own Gho1".
      - iEval (rewrite (pctx_kind_owned K1) //) in "H".
        iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K1) //) in "Cl".
        have Hm := pctx_hmode_le K1 0. set mh := pctx_hmode K1 0.
        iSimpl in "H".
        iDestruct "H" as "[H %Hvin]". iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 #Gho1]".
        iDestruct (lc_weaken mh with "£m") as "£m"; [lia|].
        iMod (lc_fupd_elim_laterN with "£m Gho1") as "#Gho1'".
        iEval (rewrite /ofty_owned_atb bkfrz_at_thin_ptr_gen) in "Pt1". iDestruct "Pt1" as (bs ->) "Pt1".
        iApply (wp_wand with "[Pt1]"); [iApply (wp_ptr_vcell_atb_load with "BK Pt1"); [solve_ndisj|apply syn_kind_pmeta]|].
        iIntros (w) "(-> & Pt1)".
        iMod ("Cl" $! lt1' (inl (PlaceIn y)) dh1 gh1 D [] 1%Qp True%I None tπh
          with "[//] [%] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖ G' P [] [Pt1]") as "(Own & G & _)".
        { by rewrite /= Hfold. }
        { intros ??. apply prfn_rsv_in. }
        { done. }
        { apply lty_rok_in. }
        { lia. }
        { apply hole_ok_same. }
        { by intros _. }
        { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
        { done. }
        { iIntros "_ !>". iSplit; [|done]. iSplit; [|iPureIntro; by apply Hv].
          rewrite /= Hfold. iExists bπ. iSplit; [done|]. iExists y, (inr <$> bs). iSplit; [done|].
          iSplit; [done|]. rewrite /ofty_owned_atb bkfrz_at_thin_ptr_gen. iFrame "Gho1". iExists bs. by iFrame. }
        iModIntro. iSplit; [done|]. by iFrame "G Own Gho1'". }
    iApply wp_fupd.
    iApply (wp_wand with "WPr"). iIntros (v) "(-> & G & Own & %Hvin & #Gho)".
    iDestruct (shr_ty_gho_vptr_ok with "Gho") as "#Vp".
    iDestruct (shr_bor_gho_view with "Gho") as "[%Hdh1' V0]".
    iDestruct (lc_weaken (gh1 + 1) with "£g") as "£g"; [lia|].
    iMod (lc_fupd_elim_laterN with "£g V0") as "#V".
    iDestruct (shr_view_depth_mono _ _ _ _ _ (pred dh1) D with "V") as "#V'"; [lia|lia|].
    iModIntro. iApply ("HΨ" $! (pred dh1) with "[%] [%] Vp G Own £r V'"); [lia|done].
  Qed.

  Lemma wp_pshr_open_val {𝔄 𝔄'} E (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) `{!PctxNoShr K1} `{!PctxVRoot K1} κ
      (lt2 lt'': lty 𝔄') x₀ ζm D tid (v: val) (e: expr)
      (G: iProp Σ) (Ψ: val → iProp Σ) :
    Timeless G → lazyE ⊆ E → lty_fold lt'' = lty_fold lt2 →
    let lt1 := ShrLty lt2 κ in
    let lt1' := ShrLty lt'' κ in
    let y := pctx_get K1 x₀ in
    lty_wf (pctx_plug K1 lt1) →
    (lty_vin lt2 y.2 → lty_vin lt'' y.2) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[pctx_lft K1]) -∗
    G -∗ £(pshr_cred D) -∗ ⧖D -∗ WP e @ E {{ w, ⌜w = v⌝ }} -∗
    vroot_own (pctx_plug K1 lt1) (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗ ⌜pctx_in K1 x₀ ∧ lty_vin lt2 y.2⌝ -∗ vptr_ok y.1 y.2 -∗ G -∗
      vroot_own (pctx_plug K1 lt1') (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
      £(D * (3 * D + 5)) -∗
      shr_view κ (lty_fold lt2) y.2 dh D tid y.1 -∗
      Ψ (MLitV (ptr_value y.1 (syn_pmeta y.2)))) -∗
    WP Load Na1Ord (ptr_mty (syn_kind 𝔄')) (pctx_vexpr K1 e) @ E {{ Ψ }}.
  Proof. apply wp_pshr_open_val_gen; [apply _..|]. intros ??????. by apply wp_pctx_vbptrs. Qed.

  (** The address of the hole of [K2] below the shared reference: phase 1
      ([wp_pshr_open_val_gen], the cell of the reference at the address evaluated by [ea]) and
      phase 2 ([wp_pshr_hole]); the dereference of the reference has the layout [ols] of its
      referent ([wp_pshr_open]), or none (MiniRust's [Local], for the programs of oplaces). *)
  Lemma wp_pshr_open_gen {𝔅 𝔄 𝔄'} `{!Sized 𝔅} E (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) `{!PctxNoShr K1} `{!PctxVRoot K1} κ
      (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) (lt'': lty 𝔄') x₀ ζm D tid (v: val) (e ea: expr) ols
      (G: iProp Σ) (t b: bool) (Φ: val → iProp Σ) :
    pctx_vbspec K1 e ea → ols = None ∨ ols = Some (lm_strategy (syn_meta 𝔄')) →
    Timeless G → lazyE ⊆ E → lty_fold lt'' = lty_fold (pctx_plug K2 lt) →
    let lt1 := ShrLty (pctx_plug K2 lt) κ in
    let lt1' := ShrLty lt'' κ in
    let y := pctx_get K1 x₀ in
    lty_wf (pctx_plug K1 lt1) →
    (lty_vin (pctx_plug K2 lt) y.2 → lty_vin lt'' y.2) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[pctx_lft K1]) -∗ (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗
    G -∗ £(pshr_cred D) -∗ ⧖D -∗ WP e @ E {{ w, ⌜w = v⌝ }} -∗
    vroot_own (pctx_plug K1 lt1) (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗
      ⌜pctx_in K1 x₀ ∧ pctx_vin K2 y.2 ∧ lty_vin lt (pctx_get K2 y.2) ∧ pctx_feq K2 lt ∧
        thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) (syn_align 𝔅)⌝ -∗
      G -∗
      vroot_own (pctx_plug K1 lt1') (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
      node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 y.2) dh D tid
        (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) -∗
      Φ (pe_tres t false (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) PMThin)) -∗
    WP pe_eval t b (pctx_place K2 (PEDeref (syn_kind 𝔄') ols
      (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔄')) ea)))) @ E {{ Φ }}.
  Proof.
    iIntros (Hea Hols ? HE Hfold lt1 lt1' y Hwf Hv) "#LFT #PROPH #UNIQ #Gu #Gs G £ #⧖ WPe Own HΦ".
    have ? : PctxSized K2 by apply (pctx_sized_shr_of_wf K1 κ K2 lt Hwf).
    have ?: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|done]. }
    iApply (wp_pshr_hole E κ K2 lt y D tid _ _ _ true _ t b with "Gs");
      [intros _; apply pctx_place_kind_thin; [done|apply syn_kind_sized, sized]|done|by eapply pctx_mok_shr_of_wf|].
    iApply (wp_pshr_open_val_gen _ K1 κ (pctx_plug K2 lt) lt'' x₀ ζm D tid v e ea G
      with "LFT PROPH UNIQ Gu G £ ⧖ WPe Own"); [done..|].
    iIntros (dh Hdh [Hin1 Hvin]) "#Vp0 G Own £r #V".
    iDestruct (vptr_ok_salign with "Vp0") as %Hal0.
    iPoseProof "V" as "[Pt _]". iDestruct (vbytes_grd_valid with "Pt") as %Hvv. iClear "Pt".
    apply lty_vin_plug in Hvin as (Hvin2 & Hvin & Hfe).
    iSplitR; [iExists (syn_pmeta y.2); iSplit;
      [iPureIntro; split_and!; [done|apply syn_kind_pmeta|]; intros _; split; [done|by eapply ty_vvalid_pm_valid]|];
      destruct Hols as [->| ->]; [done|];
      iApply (vptr_ok_dok with "Vp0"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|].
    iSplitR; [iApply (tail_vfacts_intro with "Vp0"); by eapply ty_vvalid_vbsize|].
    iExists dh. iFrame "G £r".
    iSplit; [iPureIntro; lia|]. iSplit; [iPureIntro; split_and!; [done|done|by apply pctx_ralign_intro]|].
    iSplit; [by iApply node_view_intro|].
    iIntros (dh' [Hdh' Hal']) "G Vh". iApply ("HΦ" with "[%] [%] G Own Vh"); [lia|by split_and!].
  Qed.

  Lemma wp_pshr_open {𝔅 𝔄 𝔄'} `{!Sized 𝔅} E (K1: pctx (at_thin_ptrₛ 𝔄') 𝔄) `{!PctxNoShr K1} `{!PctxVRoot K1} κ
      (K2: pctx 𝔅 𝔄') (lt: lty 𝔅) (lt'': lty 𝔄') x₀ ζm D tid (v: val) (e: expr)
      (G: iProp Σ) (t b: bool) (Φ: val → iProp Σ) :
    Timeless G → lazyE ⊆ E → lty_fold lt'' = lty_fold (pctx_plug K2 lt) →
    let lt1 := ShrLty (pctx_plug K2 lt) κ in
    let lt1' := ShrLty lt'' κ in
    let y := pctx_get K1 x₀ in
    lty_wf (pctx_plug K1 lt1) →
    (lty_vin (pctx_plug K2 lt) y.2 → lty_vin lt'' y.2) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗
    (G &&{↑NllftG}&&> @[pctx_lft K1]) -∗ (G &&{↑NllftG}&&> @[pctx_lft' K2 κ]) -∗
    G -∗ £(pshr_cred D) -∗ ⧖D -∗ WP e @ E {{ w, ⌜w = v⌝ }} -∗
    vroot_own (pctx_plug K1 lt1) (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
    (∀ dh, ⌜dh < D⌝ -∗
      ⌜pctx_in K1 x₀ ∧ pctx_vin K2 y.2 ∧ lty_vin lt (pctx_get K2 y.2) ∧ pctx_feq K2 lt ∧
        thin_ptr_aligned (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) (syn_align 𝔅)⌝ -∗
      G -∗
      vroot_own (pctx_plug K1 lt1') (pctx_vrfn K1 x₀ ζm (inl (PlaceIn y))) D tid v -∗
      node_view (pctx_slft K2 κ) (lty_fold lt) (pctx_get K2 y.2) dh D tid
        (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) -∗
      Φ (pe_tres t false (pctx_thin_ptr K2 (lty_size lt) y.2 y.1) PMThin)) -∗
    WP pe_eval t b (pctx_place K2 (ptr_root_place 𝔄' (Load Na1Ord (ptr_mty (syn_kind 𝔄')) (pctx_vexpr K1 e))))
      @ E {{ Φ }}.
  Proof.
    apply wp_pshr_open_gen; try apply _; [intros ??????; by apply wp_pctx_vbptrs|by right].
  Qed.

  (** The pointer ([b]) or the address of the whole pointee of a box whose address is the
      value of [e] (the dereference of the box loaded from [e]), from the shared view of the box:
      the guarded load of the box (by [G], [2 * (g + 1)] credits), the alignment and the vtables
      of its pointee ([vptr_ok] of the box, for the flag [aligned]) and the shared view of its
      pointee (one credit), at the metadata of the box. *)
  Lemma wp_shr_box_vb {𝔄} E (t b: bool) κ (ob: bool) n (ty: type 𝔄) (x: ~~(boxₛ 𝔄)) g tid (l: thin_ptr)
      (e: expr) (G: iProp Σ) (Φ: val → iProp Σ) :
    ↑NllftG ⊆ E →
    (G &&{↑NllftG}&&> @[κ]) -∗
    WP e @ E {{ w, ⌜w = #l⌝ ∗ ∃ d, G ∗ £(2 * (g + 1) + 1) ∗
      shr_view κ (own_ty n ty) x d g tid l ∗
      (∀ d', ⌜S d' ≤ d⌝ -∗ G -∗ shr_view κ ty x.2 d' g tid x.1.1 -∗
        Φ (pe_tres t b x.1.1 (syn_pmeta x.2))) }} -∗
    WP pe_eval t b (PEDeref (syn_kind 𝔄) (if ob then None else Some (lm_strategy (syn_meta 𝔄))) (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔄)) e))) @ E {{ Φ }}.
  Proof.
    iIntros (?) "#Gs WP".
    have Hk := syn_kind_pmeta x.2.
    (* The load of the box, after [e]. *)
    iAssert (WP Load Na1Ord (ptr_mty (syn_kind 𝔄)) e @ E {{ v, ⌜v = MLitV (ptr_value x.1.1 (syn_pmeta x.2))⌝ ∗
      pe_dok E (syn_kind 𝔄) (lm_strategy (syn_meta 𝔄)) x.1.1 (syn_pmeta x.2) ∗
      Φ (pe_tres t b x.1.1 (syn_pmeta x.2)) }})%I
      with "[WP]" as "WPl".
    { wp_bind e. iApply wp_fupd. iApply (wp_wand with "WP").
      iIntros (w) "(-> & %d & G & £ & #(Pt & Shr) & HΦ)". destruct x as [[l' bs'] z]. simpl.
      have ? : Sized (boxₛ 𝔄) by done.
      iEval (rewrite vbytes_grd_sized) in "Pt".
      iDestruct "Shr" as "(%Hvl' & #Vp & Shr)".
      destruct d as [|d']; [by iDestruct "Shr" as "[]"|].
      iDestruct "£" as "[£g £1]".
      iMod (lc_fupd_elim_later with "£1 Shr") as "#[Pt' Shr']". iModIntro.
      iAssert (ptr_vgrd G (g + 1) l l' (syn_pmeta z)) as "#Gp".
      { iApply (ptr_vgrd_trans_r with "Gs").
        iApply (bytes_grd_box_gen _ _ _ ((l', bs'), z));
          [by eapply ty_vvalid_ptr_valid|by eapply ty_vvalid_pm_valid|done]. }
      rewrite -Hk. iApply (wp_ptr_vload_guarded with "Gp G £g"); [done|]. iIntros "G".
      iSplit; [done|]. iDestruct (vbytes_grd_valid with "Pt'") as %Hvv.
      (iSplitR; [rewrite Hk; iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]) || (rewrite Hk; iApply (pe_dokm_intro with "[]"); [iApply pe_dokm_own; iApply (vptr_ok_dok with "Vp"); by eapply lm_valid_tvalid, ty_vvalid_lm_valid|]).
      iApply ("HΦ" $! d' with "[%] G"); [lia|]. by iFrame "Pt' Shr'". }
    iApply wp_pe_eval. cbn [pe_wp].
    iApply (wp_wand with "WPl"). iIntros (v) "(-> & Dok & HΦ)".
    iExists x.1.1, (syn_pmeta x.2). iSplit; [iPureIntro; split; [done|apply syn_kind_pmeta]|].
    iApply (pe_dokm_intro with "[Dok] HΦ"). by iApply (pe_dokm_own with "Dok").
  Qed.
End pshr_addr.

(** * Rules *)

Section typing.
  Context `{!typeG Σ}.

  (** ** (a) Changing the view of the referent of a shared reference *)

  (** At the root: the interpretation of [ShrLty lt κ] at a value is the leaf of its folded
      type and the variants, so the view of the referent can be changed for one with the
      same folded type and fewer variant constraints, without a program step. *)
  Lemma tctx_change_vplace_shr {ℭ 𝔅} E L p κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ y, lty_vin lt y → lty_vin lt' y) → lty_wf_to (pctx_pos (PShr κ K2)) lt lt' →
    tctx_incl E L +[p ◁ₗ ShrLty (pctx_plug K2 lt) κ] +[p ◁ₗ ShrLty (pctx_plug K2 lt') κ]
      (λ post '-[x], post -[x]).
  Proof.
    intros Hf Hn Hv Ht.
    have Hf': lty_fold (pctx_plug K2 lt') = lty_fold (pctx_plug K2 lt) by apply lty_fold_plug_eq'.
    have Hn' := lty_num_receipts_plug_le K2 lt lt' Hn.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[x ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp Hwf D) "(⧖ & ⧗ & %d & %g & %Hle & Leaf & %Hvin)".
    iModIntro. iExists -[(x, ζm)]. iFrame "Obs". iSplit; [|done].
    iExists v. iSplit; [done|]. iSplit; [iPureIntro; by apply (lty_wfg_shr_change _ κ K2 lt lt')|].
    iExists D. iFrame "⧖". rewrite /lty_vnrc /=.
    iSplitL "⧗"; [iApply (cumulative_time_receipt_mono with "⧗"); apply Hn'|].
    iExists d, g. iSplit; [done|]. rewrite Hf'. iFrame "Leaf". iPureIntro.
    move: Hvin. rewrite /=. apply lty_vin_plug_change; [done|]. apply Hv.
  Qed.

  (** Below a root pointer, at the hole of [K]: an instance of [type_change_vplace_instr]. *)
  Lemma vplace_conv_shr {ℭ 𝔄} (K: pctx (at_thin_ptrₛ ℭ) 𝔄) κx κ (lt lt': lty ℭ) :
    lty_fold lt' = lty_fold lt → (∀ y, lty_vin lt y → lty_vin lt' y) →
    vplace_conv K κx (ShrLty lt κ) (ShrLty lt' κ) (=).
  Proof.
    intros Hf Hv. apply vplace_conv_same; [by intros _|done|].
    iIntros (bk iv [m|κ' ξi] y ζm q tπ d g tid l); rewrite /=; iIntros "[H %Hin]";
      rewrite Hf; iFrame "H"; iPureIntro; by apply Hv.
  Qed.

  Lemma vplace_conv_shr_unfold {𝔅 𝔄} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κx κ (ty: type 𝔅) :
    vplace_conv K κx (OfTy (&shr{κ} ty)%T) (ShrLty (OfTy ty) κ) (=).
  Proof.
    apply vplace_conv_same; [by intros _|done|].
    iIntros (bk iv [m|κ' ξi] y ζm q tπ d g tid l); rewrite /=; iIntros "H"; by iFrame "H".
  Qed.

  Lemma vplace_conv_shr_fold {𝔅 𝔄} (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) κx κ (ty: type 𝔅) :
    vplace_conv K κx (ShrLty (OfTy ty) κ) (OfTy (&shr{κ} ty)%T) (=).
  Proof.
    apply vplace_conv_same; [by intros _|done|].
    iIntros (bk iv [m|κ' ξi] y ζm q tπ d g tid l); rewrite /=; iIntros "[H _]"; by iFrame "H".
  Qed.

  Lemma ghost_unfold_vplace_shr {𝔅 𝔄} E L p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (&shr{κ} ty)%T)) +[] (pctx_plug K (ShrLty (OfTy ty) κ)) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=));
        [by apply lctx_lft_alive_static_r|done|done|done|done|by apply pctx_hnsl_nslice|
         apply lty_wf_to_all=> s; by apply lty_wfg_unfold_shr|by intros ?? ->|apply vplace_conv_shr_unfold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_unfold_oplace_shr_instr {𝔅 𝔄} E L I p n (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (&shr{κ} ty)%T)] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (ShrLty (OfTy ty) κ)])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_unfold_vplace_shr _ _ _ (POwn n K)). Qed.

  Lemma ghost_fold_vplace_shr {𝔅 𝔄} E L p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (ShrLty (OfTy ty) κ)) +[] (pctx_plug K (OfTy (&shr{κ} ty)%T)) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=));
        [by apply lctx_lft_alive_static_r|done|done|done|done|by apply pctx_hnsl_nslice|
         apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
         by intros ?? ->|apply vplace_conv_shr_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_fold_oplace_shr_instr {𝔅 𝔄} E L I p n (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      κ (ty: type 𝔅) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (ShrLty (OfTy ty) κ)] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (&shr{κ} ty)%T)])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_fold_vplace_shr _ _ _ (POwn n K)). Qed.

  (** Changing the view of the hole of [K2] below the shared reference at the hole of [K]:
      e.g. unfolding a pair, an owned pointer, a unique borrow or a shared reference
      ([ShrLty] again) below [PShr]. *)
  Lemma type_change_vplace_shr_instr {ℭ 𝔅 𝔄} E L I p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      `{!PctxVRoot K} κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ y, lty_vin lt y → lty_vin lt' y) → lty_wf_to (pctx_pos (PShr κ K2)) lt lt' →
    typed_instr E L I +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt) κ)] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 lt') κ)])
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv Hf Hn Hv Ht.
    have Hf': lty_fold (pctx_plug K2 lt') = lty_fold (pctx_plug K2 lt) by apply lty_fold_plug_eq'.
    eapply typed_instr_tr_impl; [|apply (type_change_vplace_instr _ _ _ _ K static _ _ (=));
      [by apply lctx_lft_alive_static_r|by rewrite /= Hf'|done|..|by intros ?? ->|apply vplace_conv_shr; [done|]]].
    - intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
      simpl in *. subst. by rewrite pctx_set_get.
    - intros e mm. rewrite /=. by apply lty_num_receipts_plug_le.
    - done.
    - by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s. by apply (lty_wfg_shr_change _ κ K2 lt lt').
    - intros y. apply lty_vin_plug_change; [done|]. apply Hv.
  Qed.

  Lemma type_change_oplace_shr_instr {ℭ 𝔅 𝔄} E L I p n (K: pctx (at_thin_ptrₛ 𝔅) 𝔄) `{!PctxNoShr K}
      κ (K2: pctx ℭ 𝔅) (lt lt': lty ℭ) :
    lctx_lft_alive E L (pctx_lft K) →
    lty_fold lt' = lty_fold lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    (∀ y, lty_vin lt y → lty_vin lt' y) → lty_wf_to (pctx_pos (PShr κ K2)) lt lt' →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (ShrLty (pctx_plug K2 lt) κ)] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (ShrLty (pctx_plug K2 lt') κ)])
      (λ post '-[x], post -[x]).
  Proof. intros. by apply (type_change_vplace_shr_instr _ _ _ _ (POwn n K)). Qed.

  (* (b) Reading a leaf below a shared reference: the read access [wp_vplace_racc] of
     [place_read.v] ([shr_view_copy] and the guard of the bytes of the shared view). *)

  (* (c) The shared borrow of a sub-place below a shared reference is
     [type_share_place_instr] of [place_fat.v]. *)
End typing.

(** * (d) Case analysis on a sum below a shared reference *)

Section case.
  Context `{!typeG Σ}.

  (** Reading the discriminant of an enum from its shared view (guarded loads of its
      bytes, possibly in the payload). The bytes are frozen: they are fixed outside the
      guard ([bytes_grd]), so each read of the discriminator, which opens the guard anew,
      reads the same bytes: the discriminator may read any number of times (each read is
      paid with the credits of a time receipt); it reads plain bytes. After the step of
      [GetDiscr]. *)
  Lemma wp_discr_expr_shr_view {EL 𝔄l} E κ (tyl: typel 𝔄l) j a dh D tid (l: thin_ptr) n
      (G: iProp Σ) (Φ: val → iProp Σ) :
    ↑advN ∪ ↑timeN ⊆ E → ↑NllftG ⊆ E ∖ ↑advN → (2 * (D + 1) ≤ advance_credits n)%nat →
    time_ctx -∗ ⧖n -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗
    shr_view κ (enum_ty EL tyl) (pinj j a) dh D tid l -∗
    (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP discr_expr (enum_discr EL 𝔄l) l @ E {{ Φ }}.
  Proof.
    iIntros (???) "#TIME #⧖ #Gκ G #(Pt & _) HΦ".
    iDestruct "Pt" as "[_ (%fbs & #Pt')]". rewrite vbytes_frz_sized.
    iApply (wp_discr_expr_fbytes_frozen _ _ _ j l G (bytes_frz (enum_ty EL tyl) l (pinj j a) fbs) fbs
      (thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l)) ∧
       decode_discr (enum_discr EL 𝔄l) (fb_erase <$> fbs) = Some (Z.of_nat (fin_to_nat j)))
      (D + 1) n with "TIME ⧖ [] [] G HΦ"); [done|done|done|by intros []|by intros []| |].
    { iApply (guards_transitive_right with "Gκ Pt'"). }
    iIntros "!> [%Hal (%R & %fv & Hfbs & (%Hfb & %HR & %Hfv) & C)]". iSplit.
    { iPureIntro. split; [by rewrite -(ty_align_eq (enum_ty EL tyl))|by eapply ty_fbytes_discr]. }
    iFrame "Hfbs". iIntros "Hfbs". iSplit; [done|]. iExists R, fv. iFrame. by iPureIntro.
  Qed.

  (** The alignment of an enum from its shared view, by opening the guard of its rest
      (with credits): the step of [GetDiscr] checks it. *)
  Lemma shr_view_enum_aligned {EL 𝔄l} F κ (tyl: typel 𝔄l) j a dh D tid (l: thin_ptr) (G: iProp Σ) :
    ↑NllftG ⊆ F →
    (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £(D + 1) -∗
    shr_view κ (enum_ty EL tyl) (pinj j a) dh D tid l ={F}=∗
      G ∗ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l))⌝.
  Proof.
    iIntros (?) "#Gκ G £ #(Pt & _)".
    iDestruct "Pt" as "[_ (%fbs & #Pt')]". rewrite vbytes_frz_sized.
    iAssert (G &&{↑NllftG; D + 1}&&> bytes_frz (enum_ty EL tyl) l (pinj j a) fbs)%I as "#Guard".
    { iApply (guards_transitive_right with "Gκ Pt'"). }
    iMod (guards_extract_persistent_later G _ ⌜thin_ptr_aligned l (syn_align (enumₛ EL 𝔄l))⌝%I
      with "Guard G []") as "Upd"; [done|by iIntros "[%Hal _] !%"; rewrite -(ty_align_eq (enum_ty EL tyl))|].
    iMod (lc_fupd_elim_laterN with "£ Upd") as "Upd". by iMod "Upd".
  Qed.

  Lemma wp_get_discr_shr_view {EL 𝔄l} E κ (tyl: typel 𝔄l) j a dh D tid (l: thin_ptr) n
      (G: iProp Σ) (Φ: val → iProp Σ) :
    ↑advN ∪ ↑timeN ⊆ E → ↑NllftG ⊆ E ∖ ↑advN → (2 * (D + 1) ≤ advance_credits n)%nat →
    time_ctx -∗ ⧖n -∗ (G &&{↑NllftG}&&> @[κ]) -∗ G -∗ £(D + 1) -∗
    shr_view κ (enum_ty EL tyl) (pinj j a) dh D tid l -∗
    (G -∗ Φ (MLitV (VInt (Z.of_nat (fin_to_nat j))))) -∗
    WP GetDiscr (syn_mty (enumₛ EL 𝔄l)) #(l) @ E {{ Φ }}.
  Proof.
    iIntros (???) "#TIME #⧖ #Gκ G £ #V HΦ".
    iMod (shr_view_enum_aligned E with "Gκ G £ V") as "[G %Hal]"; [set_solver|].
    rewrite syn_align_enum in Hal. rewrite syn_mty_enum. wp_pure (GetDiscr _ _).
    by iApply (wp_discr_expr_shr_view with "TIME ⧖ Gκ G V HΦ").
  Qed.

  Lemma advance_credits_view D : (2 * (D + 1) ≤ advance_credits D)%nat.
  Proof. rewrite /advance_credits. lia. Qed.

  (** The address of a hole is not a value. *)
  Lemma pctx_vexpr_tc_not_val {𝔅 𝔄} (K: pctx 𝔅 𝔄) e : TCEq (to_val (pctx_vexpr K e)) None.
  Proof. rewrite /pctx_vexpr /pe_addr /=. constructor. Qed.

  (** At the root: case analysis on the sum at the hole of [K2], below the shared reference
      at the root; the branch of the variant [i] gets the view
      [SumLty EL tyl i (OfTy (tyl +!! i))] at the hole. The address of the hole is computed
      with the credits of a time receipt; each read of the discriminator is paid with the
      credits of another one. *)
  Lemma type_case_vplace_pshr_root {EL 𝔄l 𝔅 𝔅l 𝔇} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I (C: cctx 𝔇) p κ (K2: pctx (enumₛ EL 𝔄l) 𝔅)
      (tyl: typel 𝔄l) (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft' K2 κ) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ ShrLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (PShr κ K2) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K2 x.1.2) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    move=> -> Alv. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [x ζm].
    iDestruct "Tp" as (v Hp) "Tp". rewrite vplace_own_eq.
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have ? : PctxSized K2 := pctx_sized_shr_of_wf PHole κ K2 _ Hwf.
    have Hwf' : ∀ j, lty_wf (ShrLty (pctx_plug K2 (SumLty EL tyl j (OfTy (tyl +!! j)))) κ).
    { intros j. apply (lty_wf_plug_shr_change PHole κ K2 (OfTy (enum_ty EL tyl))); [|by rewrite lty_fold_sum_ofty|done].
      apply lty_wf_to_all=> s. apply lty_wfg_unfold_sum; [apply _|done..]. }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct (to_xsum (pctx_get K2 x.2)) as [j a] eqn:Hj.
    have Hz: pinj j a = pctx_get K2 x.2.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K2 x.2)) Hj. }
    try rewrite -Hz.
    wp_bind (GetDiscr _ _)%E. iApply wp_fupd.
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hs & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). iApply pctx_lft'_slft. exact (pctx_no_opened_shr_of_wf PHole _ _ _ Hwf). }
    set lt'' := pctx_plug K2 (SumLty EL tyl j (OfTy (tyl +!! j))).
    (* The address is computed with the credits of a time receipt. *)
      wp_bind (pctx_vexpr _ p).
      iApply (wp_persistent_time_receipt with "TIME ⧖"); try apply pctx_vexpr_tc_not_val; try solve_ndisj.
      iIntros "£ _". iDestruct (lc_weaken (pshr_cred D + (D + 1)) with "£") as "[£a £d]";
        [have := pshr_cred_step D; lia|].
      iApply (wp_pshr_open_root _ κ K2 (OfTy (enum_ty EL tyl)) lt'' x D tid v p (fractional.half γh)
        with "Hs H1 £a [] Own"); [solve_ndisj| |..].
      { apply lty_fold_plug_eq'. by rewrite lty_fold_sum_ofty. }
      { apply lty_vin_plug_change; [by rewrite lty_fold_sum_ofty|].
        intros _. by rewrite -Hz /= psum_proj_pinj. }
      { by eapply (pctx_mok_shr_of_wf PHole). }
      { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
      iIntros (dh Hdh (Hin2 & Hvin & _)) "H1 Own #V".
      rewrite -Hz.
      iApply (wp_get_discr_shr_view with "TIME ⧖ Hsl H1 £d V"); [solve_ndisj|solve_ndisj|
        apply advance_credits_view|].
      iIntros "H1".
      iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
      iModIntro.
      wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
      iDestruct (big_sepN_lookup _ _ j with "el") as "el".
      iApply ("el" $! _ ((x, ζm) -:: xl)
        with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= ?. by rewrite ?to_xsum_pinj. }
      iFrame "T". iExists _. iSplit; [done|]. rewrite vplace_own_eq. iSplit; [done|]. iExists D. iFrame "⧖ Own".
      rewrite /lty_vnrc /= /lt'' !lty_num_receipts_plug /=. iFrame "⧗p".
  Qed.

  (** The case on the sum at the hole of [K2], below the shared reference stored at the hole
      of [K], whose cell is at the address evaluated by [ea] ([pctx_vbspec]); the dereference
      of the reference has the layout [ols] of its referent, or none ([wp_pshr_open_gen]). *)
  Lemma type_case_vplace_pshr_gen {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I (C: cctx 𝔇) p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (T: tctx 𝔅l) el el' trl ea ols :
    pctx_vbspec K p ea → ols = None ∨ ols = Some (lm_strategy (syn_meta 𝔅)) →
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft' K2 κ) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pe_addr (pctx_place K2 (PEDeref (syn_kind 𝔅) ols
        (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔅)) ea)))))) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K2 (pctx_get K x.1).2) in
        (trl -!! i) post (x -:: cl))%type.
  Proof. 
    move=> Hea Hols -> Alv1 Alv2. iIntros "el".
    iIntros (tid [x xl] mask post iκs) "#LFT #LCNT #TIME #PROPH #UNIQ #E L I C /=[Tp T] #Obs".
    destruct x as [x₀ ζm].
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    iDestruct (Alv1 with "LCNT L E") as "#Alv1". iDestruct (Alv2 with "LCNT L E") as "#Alv2".
    set y := pctx_get K x₀.
    destruct (to_xsum (pctx_get K2 y.2)) as [j a] eqn:Hj.
    have Hz: pinj j a = pctx_get K2 y.2.
    { by rewrite -(semi_iso' to_xsum of_xsum (pctx_get K2 y.2)) Hj. }
    try rewrite -Hz.
    wp_bind (GetDiscr _ _)%E. iApply wp_fupd.
    iMod (llctx_interp_make_guarded_lft with "Alv1 L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft' K2 κ])%I as "#Hs".
    { iApply (guards_transitive with "Ghalf Alv2"). }
    set lt'' := pctx_plug K2 (SumLty EL tyl j (OfTy (tyl +!! j))).
    wp_bind (pe_addr _).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); try (rewrite pe_addr_not_val; constructor);
      try solve_ndisj.
    iIntros "£ _". iDestruct (lc_weaken (pshr_cred D + (D + 1)) with "£") as "[£a £d]";
      [have := pshr_cred_step D; lia|].
    iApply (wp_pshr_open_gen _ K κ K2 (OfTy (enum_ty EL tyl)) lt'' x₀ ζm D tid _ p ea ols
      (fractional.half γh) false false with "LFT PROPH UNIQ Hu Hs H1 £a ⧖ [] Own"); [done|done|solve_ndisj| |..].
    { apply lty_fold_plug_eq'. by rewrite lty_fold_sum_ofty. }
    { done. }
    { apply lty_vin_plug_change; [by rewrite lty_fold_sum_ofty|].
      intros _. by rewrite -/y -Hz /= psum_proj_pinj. }
    { iApply wp_wand; [by iApply wp_eval_path|]. by iIntros (?) "->". }
    iIntros (dh Hdh (Hin1 & Hin2 & Hvin & _)) "H1 Own #V".
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_slft K2 κ])%I as "#Hsl".
    { iApply (guards_transitive with "Hs"). iApply pctx_lft'_slft. exact (pctx_no_opened_shr_of_wf _ _ _ _ Hwf). }
    rewrite -Hz.
    iApply (wp_get_discr_shr_view with "TIME ⧖ Hsl H1 £d V"); [solve_ndisj|solve_ndisj|
      apply advance_credits_view|].
    iIntros "H1".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro.
    wp_case. { split; [lia|]. by rewrite Nat2Z.id -vlookup_lookup plistc_to_vec_lookup. }
    iDestruct (big_sepN_lookup _ _ j with "el") as "el".
    iApply ("el" $! _ ((x₀, ζm) -:: xl)
      with "LFT LCNT TIME PROPH UNIQ E L I C [-] []"); last first.
    { iApply proph_obs_impl; [|done]=>/= ?. by rewrite ?to_xsum_pinj. }
    iFrame "T". iExists _. iSplit; [done|].
    iApply (vplace_own_close with "⧖ [⧗p]");
      [apply (lty_wf_plug_shr_change K κ K2 (OfTy (enum_ty EL tyl))); [|by rewrite lty_fold_sum_ofty|done];
       apply lty_wf_to_all=> s; apply lty_wfg_unfold_sum; [apply _|done..]| |done].
    rewrite (lty_vnrc_plug_eq K (ShrLty lt'' κ) (ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ)) //.
    by rewrite /= /lt'' (lty_num_receipts_plug_eq K2 (SumLty EL tyl j (OfTy (tyl +!! j))) (OfTy (enum_ty EL tyl))).
  Qed.

  (** Case analysis on the sum at the hole of [K2], below the shared reference at the hole
      of [K]: the discriminant is read through the view (guarded typed loads, for a
      discriminator that reads once), and the branch of the
      variant [i] gets the place with the view [SumLty EL tyl i (OfTy (tyl +!! i))] at the
      hole (the referent does not change, so the variant is recorded in the place type,
      [lty_vin]). *)
  Lemma type_case_vplace_pshr {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} `{!TCForall Sized 𝔄l} `{!Sized 𝔅} E L I (C: cctx 𝔇) p (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft' K2 κ) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗ pctx_plug K (ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l)) (pctx_vexpr (pctx_app K (PShr κ K2)) p)) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K2 (pctx_get K x.1).2) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros. rewrite pctx_vexpr_app. cbn [pctx_vrkind]. rewrite {1}/pctx_vexpr. cbn [pctx_place].
    apply type_case_vplace_pshr_gen; try apply _; try done;
      [intros ??????; by apply wp_pctx_vbptrs|by right].
  Qed.

  (** The same below a box at the root of an oplace: the shared reference is loaded from the
      address of the hole of [K] in the box, and dereferenced without the flag [aligned]
      (MiniRust's [Local]: the oplace program [pctx_expr]). *)
  Lemma type_case_oplace_pshr {EL 𝔄l 𝔅 𝔄 𝔅l 𝔇} `{!TCForall Sized 𝔄l} `{!Sized 𝔅, !Sized 𝔄} E L I (C: cctx 𝔇) p n (K: pctx (at_thin_ptrₛ 𝔅) 𝔄)
      `{!PctxNoShr K} κ (K2: pctx (enumₛ EL 𝔄l) 𝔅) (tyl: typel 𝔄l)
      (T: tctx 𝔅l) el el' trl :
    IntoPlistc el el' →
    lctx_lft_alive E L (pctx_lft K) →
    lctx_lft_alive E L (pctx_lft' K2 κ) →
    ([∗ nat] i < length 𝔄l, typed_body E L I C
      (p ◁ₗown{n} pctx_plug K (ShrLty (pctx_plug K2 (SumLty EL tyl i (OfTy (tyl +!! i)))) κ) +:: T)
      (el' -!! i) (trl -!! i)) -∗
    typed_body E L I C (p ◁ₗown{n} pctx_plug K (ShrLty (pctx_plug K2 (OfTy (enum_ty EL tyl))) κ) +:: T)
      (case: (GetDiscr (syn_mty (enumₛ EL 𝔄l))
        (pctx_vexpr (PShr κ K2) (Load Na1Ord (ptr_mty MKThin) (pctx_expr K p)))) of el)
      (λ post '(x -:: cl), let 'xinj i _ := to_xsum (pctx_get K2 (pctx_get K x.1.2).2) in
        (trl -!! i) post (x -:: cl))%type.
  Proof.
    intros. rewrite (_: pctx_vexpr (PShr κ K2) (Load Na1Ord (ptr_mty MKThin) (pctx_expr K p)) =
      pe_addr (pctx_place K2 (PEPtr 𝔅 (PEVal (Load Na1Ord (ptr_mty (syn_kind 𝔅)) (pctx_expr K p)))))); last first.
    { rewrite /pctx_vexpr. cbn [pctx_place]. have -> : syn_kind 𝔅 = MKThin by apply syn_kind_sized, sized. done. }
    apply (type_case_vplace_pshr_gen E L I C p (PLocal n K) κ K2 tyl T el el'); try apply _;
      try done; [apply pctx_vbspec_own_at|by right].
  Qed.
End case.

(** * (e) Resolving and dropping places with shared references *)

Section rslv.
  Context `{!typeG Σ}.

  (** A shared reference (with any view of its referent) is a leaf: it is forgotten (its
      ownership is persistent; nothing below it is owned), and its memory, the bytes of the
      pointer, is given back ([lty_omem]). With [type_drop_oplace_deep_instr], owned places
      containing shared references are dropped. *)
  Lemma lty_rslv_shr {𝔄} E L (lt: lty 𝔄) κ : lty_rslv E L (ShrLty lt κ) (λ _ _ _ _, True).
  Proof. apply (lty_rslv_of _ _ _ (λ _ _, True)), lty_resolve_just. Qed.

  (** A place rooted at a shared reference is dropped: its ownership is persistent. *)
  Lemma tctx_drop_vplace_shr {𝔄} E L p κ (lt: lty 𝔄) :
    tctx_incl E L +[p ◁ₗ ShrLty lt κ] +[] (λ post _, post -[]).
  Proof.
    split; [intros ?? Eq [? []] ??; by apply Eq|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ _ Obs".
    iModIntro. iExists -[]. by iFrame "Obs".
  Qed.
End rslv.
