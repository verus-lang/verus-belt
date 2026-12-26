From iris.proofmode Require Import proofmode.
From iris.algebra Require Import list numbers.
From lrust.typing Require Import lft_contexts bytes_layout.
From lrust.typing Require Export type.
From guarding Require Import guard tactics guard_later_pers.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Structs

[struct_ty L tyl : type (structₛ L 𝔄l)] is a struct with fields of types [tyl], laid out by
the explicit layout [L] (see [design_docs/minirust-layout.md], §7). Its value is the
[plist] of the values of the fields. The layout only determines the bytes (through
[syn_mty (structₛ L 𝔄l)], [struct_mty]); the ghost parts are those of the fields:
[struct_ty L tyl] is [gstruct_of L false tyl], whose predicates are those of
[fields_ty tyl : type (Π! 𝔄l)], the list of the fields at the logical (zero-sized) type
[Π! 𝔄l] (built from [fields_nil_ty] and [fields_cons_ty]), with the bytes of a struct of
layout [L]. The place type of a struct ([StructLty] in [typing/ltype.v]) is likewise the list of the
place types of its fields under the layout.

A struct whose last field is its tail (MiniRust's [unsized_field], which may be dynamically
sized; [design_docs/layout-meta-and-slices.md], §13) is [tstruct_ty L tyl : type (tstructₛ L
𝔄l)], with the head layout [L]. Both are [gstruct_ty L u tyl : type (gstructₛ L u 𝔄l)] (and
[gstruct_of L u]), at the flag [u = false] and [u = true]: the flag only changes the layout
([syn_meta]), so every definition and instance below is stated at any [u]. *)

Implicit Type 𝔄 𝔅 ℭ 𝔇: syn_type.

Section struct.
  Context `{!typeG Σ}.

  Program Definition fields_nil_ty : type (Π! []) :=
    {| ty_lfts := [];
       ty_E := [];
       ty_gho_own x d g tid := True%I;
       ty_gho_res x d g tid := True%I;
       ty_gho_pers x d g tid := True%I;
       ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
       ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
       ty_shr κ x d g tid := True%I;
    |}%I.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation. intros. iIntros. done. Qed.
  Next Obligation. iIntros. done. Qed.
  Next Obligation. iIntros. done. Qed.
  Next Obligation. iIntros. done. Qed.
  Next Obligation.
    iIntros. iFrame. iModIntro. iApply step_fupdN_intro; [done|].
    by iApply bi.laterN_intro.
  Qed.
  Next Obligation. solve_guard_proph_nil. Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation. by iIntros. Qed.
  Next Obligation.
    intros. simpl. iIntros "_ _ _ G _ !>". iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro.
    iModIntro. iFrame "G". iSplit; [done|]. by iIntros "_ !> !>".
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Program Definition fields_cons_ty {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l))
      : type (Π! (𝔄 :: 𝔄l)) := {|
    ty_lfts := ty.(ty_lfts) ++ ty'.(ty_lfts);
    ty_E := ty.(ty_E) ++ ty'.(ty_E);
    ty_gho_own x d g tid := ty.(ty_gho_own) (phd x) d g tid ∗ ty'.(ty_gho_own) (ptl x) d g tid;
    ty_gho_res x d g tid := ty.(ty_gho_res) (phd x) d g tid ∗ ty'.(ty_gho_res) (ptl x) d g tid;
    ty_gho_pers x d g tid := ty.(ty_gho_pers) (phd x) d g tid ∗ ty'.(ty_gho_pers) (ptl x) d g tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := ty.(ty_shr) κ (phd x) d g tid ∗ ty'.(ty_shr) κ (ptl x) d g tid;
  |}%I.
  Next Obligation. intros ? ? ty ty' d g d' g'. move=>/= *. iIntros "[A B]".
    iDestruct ((ty_gho_own_depth_mono _ d g d' g') with "A") as "[A A']"; trivial.
    iDestruct ((ty_gho_own_depth_mono _ d g d' g') with "B") as "[B B']"; trivial.
    iFrame. iIntros "[x y]".
    iDestruct ("A'" with "x") as "A'".
    iDestruct ("B'" with "y") as "B'".
    iFrame.
  Qed.
  Next Obligation. intros ? ? ty ty' d g d' g'. move=>/= *. iIntros "[A B]".
    iDestruct ((ty_gho_pers_depth_mono _ d g d' g') with "A") as "A'"; trivial.
    iDestruct ((ty_gho_pers_depth_mono _ d g d' g') with "B") as "B'"; trivial.
    iFrame.
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' x d g tid. iIntros "[A B]".
    iDestruct (ty_gho_pers_impl with "A") as "#A1".
    iDestruct (ty_gho_pers_impl with "B") as "#B1".
    iFrame "#".
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' κ κ' x n d g tid. simpl. iIntros "#Incl [A B]".
    iSplitL "A"; [iApply (ty_shr_lft_mono ty with "Incl A")|iApply (ty_shr_lft_mono ty' with "Incl B")].
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' κ d g d' g' x tid ??. simpl. iIntros "[A B]".
    iSplitL "A"; [iApply (ty_shr_depth_mono ty with "A")|iApply (ty_shr_depth_mono ty' with "B")]; done.
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' E κ x d g tid G ??. simpl. iIntros "#LFT #Incl [P1 P2] #Gκ G Bor".
    rewrite lft_intersect_list_app.
    iAssert (κ ⊑ ty_lft ty)%I as "#Incl1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iAssert (κ ⊑ ty_lft ty')%I as "#Incl2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [solve_ndisj|].
    iApply (share_par with "Gκ G [P1 B1] [P2 B2]"); [solve_ndisj|..].
    - iIntros (W ?) "#Wκ W". by iApply (ty_share with "LFT Incl1 P1 Wκ W B1").
    - iIntros (W ?) "#Wκ W". by iApply (ty_share with "LFT Incl2 P2 Wκ W B2").
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' κ [x xs] n d g tid R. simpl.
    iIntros "#LFT #Incl [S1 S2]". rewrite lft_intersect_list_app.
    iDestruct (ty_shr_guard_proph _ _ _ n _ _ _ R with "LFT [] S1") as "G1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iDestruct (ty_shr_guard_proph _ _ _ n _ _ _ R with "LFT [] S2") as "G2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    by iApply (proph_grd_laterN_pair _ _ _ _ (λ a b, a -:: b) with "G1 G2").
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' x d g tid. iIntros "[A B]".
    iSplitL "A"; [iApply (ty_gho_res_of_own ty with "A")|iApply (ty_gho_res_of_own ty' with "B")].
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' x d g tid. iIntros "[A B]".
    iSplitL "A"; [iApply (ty_gho_pers_of_res ty with "A")|iApply (ty_gho_pers_of_res ty' with "B")].
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' E κ x d g tid G ??. simpl. iIntros "#LFT #Incl #Gκ G [R1 R2]".
    rewrite lft_intersect_list_app.
    iAssert (κ ⊑ ty_lft ty)%I as "#Incl1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iAssert (κ ⊑ ty_lft ty')%I as "#Incl2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iMod (share_par with "Gκ G [R1] [R2]") as "Upd"; [solve_ndisj|..].
    - iIntros (W ?) "#Wκ W". by iApply (ty_share_res with "LFT Incl1 Wκ W R1").
    - iIntros (W ?) "#Wκ W". by iApply (ty_share_res with "LFT Incl2 Wκ W R2").
    - iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & [$ I1] & [$ I2]) !>".
      iIntros "#†". iMod ("I1" with "†") as "R1". iMod ("I2" with "†") as "R2".
      iModIntro. iNext. iFrame.
  Qed.
  Next Obligation.
    intros 𝔄 𝔄l ty ty' [x xs] d g tid. iIntros "[A B]".
    iDestruct (ty_gho_pers_vtable with "A") as "A". iDestruct (ty_gho_pers_vtable with "B") as "B".
    rewrite /syn_vtable_own /= big_sepL_app. iFrame.
  Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Global Instance fields_cons_ty_ne {𝔄 𝔄l} : NonExpansive2 (@fields_cons_ty 𝔄 𝔄l).
  Proof. solve_ne_type. Qed.

  Fixpoint fields_ty {𝔄l} (tyl: typel 𝔄l) : type (Π! 𝔄l) :=
    match tyl in hlist _ 𝔄l return type (Π! 𝔄l) with
    | +[] => fields_nil_ty
    | ty +:: tyl' => fields_cons_ty ty (fields_ty tyl')
    end.

  Global Instance fields_ty_ne {𝔄l} : NonExpansive (@fields_ty 𝔄l).
  Proof. move=> ???. elim; [done|]=> */=. by f_equiv. Qed.

  Lemma fields_ty_lfts {𝔄l} (tyl: typel 𝔄l) : ty_lfts (fields_ty tyl) = tyl_lfts tyl.
  Proof.
    rewrite /tyl_lfts. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. by rewrite /= IH.
  Qed.

  (** The parts of the fields [tb h++ ta]: those of [tb] and those of [ta]. *)
  Lemma fields_ty_gho_own_app {𝔄lb 𝔄la} (tb: typel 𝔄lb) (ta: typel 𝔄la) x d g tid :
    (fields_ty (tb h++ ta)).(ty_gho_own) x d g tid ⊣⊢
      (fields_ty tb).(ty_gho_own) (psepl x) d g tid ∗
      (fields_ty ta).(ty_gho_own) (psepr x) d g tid.
  Proof.
    induction tb as [|𝔄 𝔄lb ty tb IH] in x |- *; simpl; [by rewrite left_id|].
    destruct x as [x0 x]. by rewrite /= IH assoc.
  Qed.

  Lemma fields_ty_gho_pers_app {𝔄lb 𝔄la} (tb: typel 𝔄lb) (ta: typel 𝔄la) x d g tid :
    (fields_ty (tb h++ ta)).(ty_gho_pers) x d g tid ⊣⊢
      (fields_ty tb).(ty_gho_pers) (psepl x) d g tid ∗
      (fields_ty ta).(ty_gho_pers) (psepr x) d g tid.
  Proof.
    induction tb as [|𝔄 𝔄lb ty tb IH] in x |- *; simpl; [by rewrite left_id|].
    destruct x as [x0 x]. by rewrite /= IH assoc.
  Qed.

  Lemma fields_ty_shr_app {𝔄lb 𝔄la} (tb: typel 𝔄lb) (ta: typel 𝔄la) κ x d g tid :
    (fields_ty (tb h++ ta)).(ty_shr) κ x d g tid ⊣⊢
      (fields_ty tb).(ty_shr) κ (psepl x) d g tid ∗
      (fields_ty ta).(ty_shr) κ (psepr x) d g tid.
  Proof.
    induction tb as [|𝔄 𝔄lb ty tb IH] in x |- *; simpl; [by rewrite left_id|].
    destruct x as [x0 x]. by rewrite /= IH assoc.
  Qed.

  (** Every value passes the check at a type without values. *)
  Lemma check_value_never σ a v : check_value σ (never_mty a) v.
  Proof. rewrite /never_mty. by destruct v. Qed.

  (** The MiniRust values [vs] that agree with the untagged fancy values of the fields of [x]
      pass the checks at the MiniRust types of the fields ([ty_check] of each sized field;
      an unsized field has a MiniRust type without values). *)
  Lemma fields_ty_check {𝔄l} (tyl: typel 𝔄l) E x d g tid G σ fvs vs :
    ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
    mapM id (plist_to_list (pmap (λ _ x0, syn_fval x0) x)) = Some fvs →
    Forall3 fv_agree (syn_mty <$> 𝔄l) (fv_top <$> fvs) vs →
    llft_ctx -∗
    (⌜sum_list ((λ 𝔄, mty_nsafe (syn_mty 𝔄)) <$> 𝔄l) ≠ 0⌝ →
      G &&{↑NllftG}&&> @[ty_lft (fields_ty tyl)]) -∗ G -∗
    heap_ctx σ -∗ (fields_ty tyl).(ty_gho_own) x d g tid ={E}=∗
      (▷^(S g) ◇ ⌜Forall2 (check_value σ) (syn_mty <$> 𝔄l) vs⌝) ∗ G ∗ heap_ctx σ ∗
      (fields_ty tyl).(ty_gho_own) x d g tid.
  Proof.
    iIntros (?). iInduction tyl as [|𝔄 𝔄l ty tyl] "IH" forall (x fvs vs);
      iIntros (Hfvs Hag) "#LFT #Gκ G σ Own".
    { destruct x. inversion Hfvs; subst. inversion Hag; subst. iFrame.
      iApply laterN_except_0_pure_intro. constructor. }
    destruct x as [x0 x]. simpl in Hfvs.
    destruct (syn_fval x0) as [fv0|] eqn:H0; [|done]. simpl in Hfvs.
    destruct (mapM id _) as [fvs'|] eqn:Hr; [|done]. simplify_eq/=.
    injection Hfvs as <-. rewrite fmap_cons in Hag.
    inversion Hag as [|? ? v0 ? ? vs' Hag0 Hag']; subst.
    iDestruct "Own" as "[O0 O]". rewrite lft_intersect_list_app.
    iAssert (|={E}=> (▷^(S g) ◇ ⌜check_value σ (syn_mty 𝔄) v0⌝) ∗ G ∗ heap_ctx σ ∗
      ty.(ty_gho_own) x0 d g tid)%I with "[G σ O0]" as ">(Hc0 & G & σ & O0)".
    { destruct (syn_fval_top_or x0 fv0 H0) as [Htop|Hk].
      - rewrite Htop in Hag0.
        iApply (ty_check with "LFT [] G σ O0"); [done|done|done|].
        iIntros (Hn). iApply (guards_transitive with "[]"); [iApply "Gκ"; iPureIntro; simpl; lia|].
        iApply llftl_intersect_incl_l.
      - (* a field of a trait-object kind is unsized: its MiniRust type has no values *)
        rewrite syn_kind_pmeta in Hk. destruct (syn_mty_unsized 𝔄) as [a Ha].
        { intros Hs. by rewrite syn_kind_sized in Hk. }
        iFrame. iModIntro. iApply laterN_except_0_pure_intro. rewrite Ha. apply check_value_never. }
    iMod ("IH" with "[//] [//] LFT [] G σ O") as "(Hc & $ & $ & O)".
    { iIntros (Hn). iApply (guards_transitive with "[]"); [iApply "Gκ"; iPureIntro; simpl in *; lia|].
      iApply llftl_intersect_incl_r. }
    iModIntro. iFrame "O0 O".
    iDestruct (laterN_except_0_pure_sep with "Hc0 Hc") as "Hc".
    iApply (laterN_except_0_pure_mono with "Hc"). intros []. by constructor.
  Qed.

  (** The MiniRust type of a struct is a struct of the MiniRust types of its fields, or (with
      an unsized tail) a type without values. *)
  Lemma gstruct_mty_cases L u 𝔄l :
    (∃ L', syn_mty (gstructₛ L u 𝔄l) = struct_mty L' (syn_mty <$> 𝔄l)) ∨
    ∃ a, syn_mty (gstructₛ L u 𝔄l) = never_mty a.
  Proof.
    rewrite /syn_mty /=. destruct u; [|left; by eexists].
    rewrite /gtail_meta. destruct (last _) as [tm|] eqn:Hl.
    - destruct tm; simpl; try destruct (lm_hasdyn _); try (right; by eexists).
      left. eexists. by rewrite -list_fmap_compose.
    - apply last_None, fmap_nil_inv in Hl as ->. left. by exists L.
  Qed.

  (** A struct whose MiniRust type is a struct type is sized. *)
  Lemma gstruct_mty_sized L u 𝔄l L' ms :
    syn_mty (gstructₛ L u 𝔄l) = struct_mty L' ms → syn_sized (gstructₛ L u 𝔄l).
  Proof.
    intros Hm. destruct (decide (syn_sized (gstructₛ L u 𝔄l))) as [|Hs]; [done|].
    destruct (syn_mty_unsized _ Hs) as [a Ha]. rewrite Ha /never_mty /struct_mty /sl_mty in Hm.
    discriminate.
  Qed.

  Lemma check_value_struct_mty σ L ms vs :
    Forall2 (check_value σ) ms vs → check_value σ (struct_mty L ms) (VTuple vs).
  Proof.
    intros Hc. rewrite /struct_mty /sl_mty check_value_tuple. intros i o f w Hf Hw.
    apply lookup_zip_with_Some in Hf as (o' & f' & [= <- <-] & _ & Hf).
    by eapply Forall2_lookup_lr.
  Qed.

  Lemma Forall3_lookup_intro {A B C} (P : A → B → C → Prop) l k k' :
    length l = length k → length k = length k' →
    (∀ i x y z, l !! i = Some x → k !! i = Some y → k' !! i = Some z → P x y z) →
    Forall3 P l k k'.
  Proof.
    revert k k'. induction l as [|x l IH]; intros [|y k] [|z k'] Hl Hk H; simpl in *;
      try lia; constructor; [by apply (H 0%nat)|].
    apply IH; [lia|lia|]. intros i. apply (H (S i)).
  Qed.

  (** A value that agrees with a tuple of fancy values at a struct type is a tuple of values
      that agree with them at the field types. *)
  Lemma fv_agree_struct_mty L ms fvs v :
    Forall mty_wf ms → length fvs = length ms → fv_agree (struct_mty L ms) (FVTuple fvs) v →
    ∃ vs, v = VTuple vs ∧ Forall3 fv_agree ms fvs vs.
  Proof.
    intros Hwf Hl Hag. have [Hlo _] := struct_lay_wf L ms Hwf.
    rewrite /struct_mty /sl_mty in Hag.
    destruct v as [| | | |vs| |]; try (simpl in Hag; by destruct fvs).
    apply (proj1 (fv_agree_tuple _ _ _ _ _)) in Hag as [Hlv Hag].
    exists vs. split; [done|]. apply Forall3_lookup_intro; [lia|lia|].
    intros i m fv w Hm Hfv Hw.
    destruct (lookup_lt_is_Some_2 (sl_offsets (struct_lay L ms)) i) as [o Ho].
    { rewrite Hlo. by eapply lookup_lt_Some. }
    eapply Hag; [|done|done]. by rewrite lookup_zip_with Ho Hm.
  Qed.

  Lemma mty_nsafe_struct_mty L ms :
    Forall mty_wf ms → mty_nsafe (struct_mty L ms) = sum_list (mty_nsafe <$> ms).
  Proof.
    intros Hwf. rewrite /struct_mty /sl_mty mty_nsafe_tuple.
    have [Hlen _] := struct_lay_wf L ms Hwf. revert Hlen.
    generalize (sl_offsets (struct_lay L ms)) as offsets. clear Hwf.
    induction ms as [|m ms IH]; intros [|o offsets] Hlen; simplify_eq/=; [done|]. by rewrite IH.
  Qed.

  (** The fields of types [tyl] as a struct of layout [L]: the predicates are those of
      [fields_ty tyl]. *)
  Program Definition gstruct_of {𝔄l} (L: struct_layout) (u: bool) (tyl: typel 𝔄l)
      : type (gstructₛ L u 𝔄l) := {|
    ty_lfts := (fields_ty tyl).(ty_lfts);
    ty_E := (fields_ty tyl).(ty_E);
    ty_gho_pers x d g tid := (fields_ty tyl).(ty_gho_pers) x d g tid ;
    ty_gho_own x d g tid := (fields_ty tyl).(ty_gho_own) x d g tid ;
    ty_gho_res x d g tid := (fields_ty tyl).(ty_gho_res) x d g tid ;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := (fields_ty tyl).(ty_shr) κ x d g tid;
  |}%I.
  Next Obligation. intros. apply ty_gho_own_depth_mono; trivial. Qed.
  Next Obligation. intros. apply ty_gho_pers_depth_mono; trivial. Qed.
  Next Obligation. intros. apply ty_gho_pers_impl. Qed.
  Next Obligation. intros. apply ty_shr_lft_mono. Qed.
  Next Obligation. intros. by apply ty_shr_depth_mono. Qed.
  Next Obligation. intros. by apply ty_share. Qed.
  Next Obligation.
    intros. iIntros "LFT Incl Shr".
    iApply (ty_shr_guard_proph (fields_ty tyl) κ x with "LFT Incl Shr").
  Qed.
  Next Obligation. intros. apply ty_gho_res_of_own. Qed.
  Next Obligation. intros. apply ty_gho_pers_of_res. Qed.
  Next Obligation. intros. by apply ty_share_res. Qed.
  Next Obligation. intros. iIntros "P". iApply (ty_gho_pers_vtable with "P"). Qed.
  Next Obligation.
    intros 𝔄l L u tyl E x d g tid G σ fv v ? Hfv Hag. iIntros "LFT Gκ G σ Own".
    cbn [syn_fval] in Hfv. destruct (mapM id _) as [fvs|] eqn:Hfvs; [|done]. simpl in Hfv.
    inversion Hfv; subst.
    have Hwf : Forall mty_wf (syn_mty <$> 𝔄l).
    { apply Forall_fmap, Forall_forall. intros. apply syn_mty_wf. }
    destruct (gstruct_mty_cases L u 𝔄l) as [[L' Hm]|[a Hm]]; rewrite Hm; rewrite Hm in Hag;
      last first.
    { iFrame. iApply laterN_except_0_pure_intro. by destruct v. }
    have Hpm := syn_pmeta_sized x (gstruct_mty_sized _ _ _ _ _ Hm). simpl in Hpm.
    rewrite Hpm in Hag. cbn [fv_tag] in Hag.
    have Hlf : length (fv_top <$> fvs) = length (syn_mty <$> 𝔄l).
    { rewrite !length_fmap. apply mapM_Some in Hfvs. apply Forall2_length in Hfvs.
      by rewrite -Hfvs length_plist_to_list. }
    destruct (fv_agree_struct_mty _ _ _ _ Hwf Hlf Hag) as (vs & -> & Hag3).
    have Hn : mty_nsafe (struct_mty L' (syn_mty <$> 𝔄l)) =
      sum_list ((λ 𝔄, mty_nsafe (syn_mty 𝔄)) <$> 𝔄l).
    { by rewrite mty_nsafe_struct_mty // -list_fmap_compose. }
    iMod (fields_ty_check with "LFT [Gκ] G σ Own") as "(Hc & $ & $ & $)"; [done|done|done| |].
    { rewrite -Hn. iApply "Gκ". }
    iModIntro. iApply (laterN_except_0_pure_mono with "Hc"). apply check_value_struct_mty.
  Qed.

  Definition gstruct_ty {𝔄l} (L: struct_layout) (u: bool) (tyl: typel 𝔄l) : type (gstructₛ L u 𝔄l) :=
    gstruct_of L u tyl.

  Global Instance gstruct_ty_ne {𝔄l} L u : NonExpansive (@gstruct_ty 𝔄l L u).
  Proof.
    intros n tyl tyl' Eq. have Eq': fields_ty tyl ≡{n}≡ fields_ty tyl' by f_equiv.
    destruct Eq' as [? ? ? ? ?]. split=>//=.
  Qed.
End struct.

Notation struct_ty L tyl := (gstruct_ty L false tyl).
Notation tstruct_ty L tyl := (gstruct_ty L true tyl).

Section struct_lfts.
  Context `{!typeG Σ}.

  Lemma struct_ty_lfts {𝔄l} L {u} (tyl: typel 𝔄l) : ty_lfts (gstruct_ty L u tyl) = tyl_lfts tyl.
  Proof. apply fields_ty_lfts. Qed.

End struct_lfts.

(** The struct laid out by [repr(C)] ([c_layout]). *)
Notation cstructₛ 𝔄l := (structₛ (c_layout (syn_mty <$> 𝔄l)) 𝔄l).
(** The index of a list of types. *)
Definition typel_idx `{!typeG Σ} {𝔄l} (tyl: typel 𝔄l) : syn_typel := 𝔄l.
Notation cstruct_ty tyl := (struct_ty (c_layout (syn_mty <$> typel_idx tyl)) tyl).

Section typing.
  Context `{!typeG Σ}.

  Global Instance fields_cons_lft_morphism {𝔄 𝔅 𝔅l} (T: type 𝔄 → type 𝔅)
      (T': type 𝔄 → type (Π! 𝔅l)) :
    TypeLftMorphism T → TypeLftMorphism T' → TypeLftMorphism (λ ty, fields_cons_ty (T ty) (T' ty)).
  Proof.
    case=> [α βs E Hα HE|α E Hα HE]; case=> [α' βs' E' Hα' HE'|α' E' Hα' HE'].
    - apply (type_lft_morphism_add _ (α ⊓ α') (βs ++ βs') (E ++ E'))=> ty.
      + rewrite lft_intersect_list_app. iApply lft_equiv_trans.
        { iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα']. }
        rewrite -!assoc (comm (⊓) (ty_lft ty) (α' ⊓ _)) -!assoc.
        repeat iApply lft_intersect_equiv_proper; try iApply lft_equiv_refl.
        iApply lft_intersect_equiv_idemp.
      + rewrite/= !elctx_interp_app HE HE' big_sepL_app -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[?H]"; iFrame "#".
    - apply (type_lft_morphism_add _ (α ⊓ α') βs (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app -assoc (comm (⊓) α' (ty_lft ty)) assoc.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + rewrite/= !elctx_interp_app HE HE' -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[?H]"; iFrame "#".
    - apply (type_lft_morphism_add _ (α ⊓ α') βs' (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app -assoc.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + by rewrite/= !elctx_interp_app HE HE' -!assoc.
    - apply (type_lft_morphism_const _ (α ⊓ α') (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + by rewrite/= !elctx_interp_app HE HE'.
  Qed.

  Global Instance fields_cons_type_ne {𝔄 𝔅 𝔅l} (T: type 𝔄 → type 𝔅)
      (T': type 𝔄 → type (Π! 𝔅l)) :
    TypeNonExpansive T → TypeNonExpansive T' →
    TypeNonExpansive (λ ty, fields_cons_ty (T ty) (T' ty)).
  Proof.
    move=> ??. split=>/=; [apply _| | |].
    - move=> *. f_equiv; by apply type_ne_ty_gho_own.
    - move=> *. f_equiv; by apply type_ne_ty_gho_pers.
    - move=> *. f_equiv; by apply type_ne_ty_shr.
  Qed.

  Global Instance fields_cons_type_contractive {𝔄 𝔅 𝔅l} (T: type 𝔄 → type 𝔅)
      (T': type 𝔄 → type (Π! 𝔅l)) :
    TypeContractive T → TypeContractive T' →
    TypeContractive (λ ty, fields_cons_ty (T ty) (T' ty)).
  Proof.
    move=> ??. split=>/=; [apply _| | |].
    - move=> *. f_equiv; by apply type_contractive_ty_gho_own.
    - move=> *. f_equiv; by apply type_contractive_ty_gho_pers.
    - move=> *. f_equiv; by apply type_contractive_ty_shr.
  Qed.

  Global Instance fields_type_ne {𝔄 𝔅l} (T: type 𝔄 → typel 𝔅l) :
    ListTypeNonExpansive T → TypeNonExpansive (fields_ty ∘ T)%T.
  Proof.
    move=> [?[->All]]. clear T. elim All. { rewrite /happly /compose. apply _. }
    move=> ?? T Tl ???. by apply fields_cons_type_ne.
  Qed.

  Global Instance fields_type_contractive {𝔄 𝔅l} (T: type 𝔄 → typel 𝔅l) :
    ListTypeContractive T → TypeContractive (fields_ty ∘ T)%T.
  Proof.
    move=> [?[->All]]. clear T. elim All. { rewrite /happly /compose. apply _. }
    move=> ?? T Tl ???. by apply fields_cons_type_contractive.
  Qed.

  (* The predicates of [gstruct_ty L u (T ty)] are those of [fields_ty (T ty)]. *)
  Global Instance struct_type_ne {𝔄 𝔅l} L {u} (T: type 𝔄 → typel 𝔅l) :
    ListTypeNonExpansive T → TypeNonExpansive (gstruct_ty L u ∘ T)%T.
  Proof.
    intros HT. have [? Ho Hp Hs] := fields_type_ne T HT.
    split; [|exact Ho|exact Hp|exact Hs].
    destruct (_ : TypeLftMorphism (fields_ty ∘ T)) as [α βs E' Hα HE|α E' Hα HE];
      [eapply type_lft_morphism_add|eapply type_lft_morphism_const]; [apply Hα|apply HE|apply Hα|apply HE].
  Qed.

  Global Instance struct_type_contractive {𝔄 𝔅l} L {u} (T: type 𝔄 → typel 𝔅l) :
    ListTypeContractive T → TypeContractive (gstruct_ty L u ∘ T)%T.
  Proof.
    intros HT. have [? Ho Hp Hs] := fields_type_contractive T HT.
    split; [|exact Ho|exact Hp|exact Hs].
    destruct (_ : TypeLftMorphism (fields_ty ∘ T)) as [α βs E' Hα HE|α E' Hα HE];
      [eapply type_lft_morphism_add|eapply type_lft_morphism_const]; [apply Hα|apply HE|apply Hα|apply HE].
  Qed.

  Global Instance fields_cons_copy {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) :
    Copy ty → Copy ty' → Copy (fields_cons_ty ty ty').
  Proof.
    move=> C1 C2. split.
    - done.
    - intros. unfold ty_gho_own, fields_cons_ty. typeclasses eauto.
    - intros. iIntros "[S1 S2]".
      iDestruct (copy_shr with "S1") as "#G1". iDestruct (copy_shr with "S2") as "#G2".
      by iApply (guards_sep_pers with "G1 G2").
  Qed.

  Global Instance fields_nil_copy : Copy (fields_nil_ty).
  Proof.
    split. - done. - by apply _. - intros. iIntros. iApply guards_true.
  Qed.

  Global Instance fields_copy {𝔄l} (tyl: typel 𝔄l) : ListCopy tyl → Copy (fields_ty tyl).
  Proof. elim; apply _. Qed.

  Global Instance fields_cons_send {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) :
    Send ty → Send ty' → Send (fields_cons_ty ty ty').
  Proof. move=> S1 S2 tid tid' x d g /=. f_equiv; [apply S1|apply S2]. Qed.

  Global Instance fields_nil_send : Send (fields_nil_ty).
  Proof. done. Qed.

  Global Instance fields_send {𝔄l} (tyl: typel 𝔄l) : ListSend tyl → Send (fields_ty tyl).
  Proof. elim; apply _. Qed.

  Global Instance fields_cons_sync {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) :
    Sync ty → Sync ty' → Sync (fields_cons_ty ty ty').
  Proof. intros S1 S2. intro tid. intro tid'. intro x. intros d g.
      destruct (S1 tid tid' (phd x) d g) as [S1g [S1gp S1s]].
      destruct (S2 tid tid' (ptl x) d g) as [S2g [S2gp S2s]].
      move=> >/=. split; [|split].
      + f_equiv; trivial.
      + f_equiv; trivial.
      + move=> ?. f_equiv; trivial.
  Qed.

  Global Instance fields_nil_sync : Sync (fields_nil_ty).
  Proof. intros. split; [|split]; trivial. Qed.

  Global Instance fields_sync {𝔄l} (tyl: typel 𝔄l) : ListSync tyl → Sync (fields_ty tyl).
  Proof. elim; apply _. Qed.

  Lemma fields_cons_resolve {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) Φ Φ' E L' :
    resolve E L' ty Φ → resolve E L' ty' Φ' →
    resolve E L' (fields_cons_ty ty ty') (λ '(a -:: b), λ π , Φ a π ∧ Φ' b π).
  Proof.
    iIntros (Rslv Rslv' ? vπ ???? Ti Ma) "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G [T1 T2]".
    iMod (fractional.frac_split_guard_in_half NllftG with "G L") as (hγ) "[F1 [F2 [#Ghalf #back]]]". { solve_ndisj. }
    iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E Ghalf F1 T1") as "ToObs"; [done|].
    iMod (Rslv' with "LFT LCNT PROPH UNIQ TIME E Ghalf F2 T2") as "ToObs'"; [done|].
    iCombine "ToObs ToObs'" as "ToObs".
    iModIntro.
    iApply (step_fupdN_wand with "ToObs").
    iIntros "[A B]".
    iMod "A". iMod "B".
    iDestruct "A" as "[A F1]".
    iDestruct "B" as "[B F2]".
    iDestruct ("back" with "F1 F2") as "G".
    iMod (fupd_mask_mono with "G") as "G". { solve_ndisj. }
    iFrame "G".
    iCombine "A B" as "C".
    iModIntro. iApply proph_obs_eq; [|done]=>/= π. destruct x; trivial.
  Qed.

  Lemma fields_resolve {𝔄l} (tyl: typel 𝔄l) Φl E L' :
    resolvel E L' tyl Φl →
    resolve E L' (fields_ty tyl) (λ al π, pforall (λ _ '(Φ, a), Φ a π) (pzip Φl al)).
  Proof.
    elim; [eapply resolve_impl; [apply resolve_just|done]|]=>/= *.
    eapply resolve_impl.
     - apply fields_cons_resolve; done.
     - intros [a al]. intros. done.
  Qed.

  Global Instance fields_nil_res_own : ResOwn (fields_nil_ty).
  Proof. done. Qed.
  Global Instance fields_cons_res_own {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) :
    ResOwn ty → ResOwn ty' → ResOwn (fields_cons_ty ty ty').
  Proof. move=> ?? x d g tid /=. by rewrite !res_own. Qed.
  Global Instance fields_res_own {𝔄l} (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @ResOwn _ _ 𝔄) tyl → ResOwn (fields_ty tyl).
  Proof. elim; apply _. Qed.

  Global Instance fields_nil_ghost_trivial : GhostTrivial (fields_nil_ty).
  Proof. intros ????. done. Qed.
  Global Instance fields_cons_ghost_trivial {𝔄 𝔄l} (ty: type 𝔄) (ty': type (Π! 𝔄l)) :
    GhostTrivial ty → GhostTrivial ty' → GhostTrivial (fields_cons_ty ty ty').
  Proof.
    intros ?? x d g tid. rewrite /=.
    iSplitL; [iApply (ghost_trivial (ty:=ty))|iApply (ghost_trivial (ty:=ty'))].
  Qed.
  Global Instance fields_ghost_trivial {𝔄l} (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @GhostTrivial _ _ 𝔄) tyl → GhostTrivial (fields_ty tyl).
  Proof. elim; apply _. Qed.

  (** The struct instances, from those of the fields. *)
  Global Instance struct_copy {𝔄l} L {u} (tyl: typel 𝔄l) : ListCopy tyl → Copy (gstruct_ty L u tyl).
  Proof.
    intros Hcopy. have [_ Hp Hs] : Copy (fields_ty tyl) by apply _. split.
    - by apply (list_copy_nocell tyl).
    - intros. apply Hp.
    - intros. apply Hs.
  Qed.
  Global Instance struct_send {𝔄l} L {u} (tyl: typel 𝔄l) : ListSend tyl → Send (gstruct_ty L u tyl).
  Proof. intros ? ?????. by apply fields_send. Qed.
  Global Instance struct_sync {𝔄l} L {u} (tyl: typel 𝔄l) : ListSync tyl → Sync (gstruct_ty L u tyl).
  Proof. intros ? tid tid' x d g. by apply fields_sync. Qed.
  Global Instance struct_res_own {𝔄l} L {u} (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @ResOwn _ _ 𝔄) tyl → ResOwn (gstruct_ty L u tyl).
  Proof. intros ? x d g tid. by apply fields_res_own. Qed.

  Global Instance struct_ghost_trivial {𝔄l} L {u} (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @GhostTrivial _ _ 𝔄) tyl → GhostTrivial (gstruct_ty L u tyl).
  Proof. intros ? x d g tid. by apply fields_ghost_trivial. Qed.

  Lemma struct_resolve {𝔄l} L {u} (tyl: typel 𝔄l) Φl E L' :
    resolvel E L' tyl Φl →
    resolve E L' (gstruct_ty L u tyl) (λ al π, pforall (λ _ '(Φ, a), Φ a π) (pzip Φl al)).
  Proof. apply fields_resolve. Qed.

  Lemma struct_resolve_just {𝔄l} L {u} (tyl: typel 𝔄l) E L' :
    resolve E L' (gstruct_ty L u tyl) (const (const True)).
  Proof. apply resolve_just. Qed.

  (** Subtyping, field-wise. *)
  Lemma struct_mapₛ_fn {𝔄l 𝔅l} L (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) (x: ~~(structₛ L 𝔄l)) :
    struct_mapₛ L fl ~~$ₛ x = plist_mapₛ fl ~~$ₛ x.
  Proof.
    revert 𝔅l fl. induction 𝔄l as [|𝔄 𝔄l IH]; intros [|𝔅 𝔅l] fl; try done.
    destruct fl as [f fl], x as [x xs]. simpl. by rewrite IH.
  Qed.

  Local Lemma fields_gho_incl {𝔄l 𝔅l} E L' (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
    subtypel E L' tyl tyl' fl →
    llctx_interp L' -∗ □ (elctx_interp E -∗
      (ty_lft (fields_ty tyl') ⊑ ty_lft (fields_ty tyl)) ∗
      (□ ∀x d g tid, (fields_ty tyl).(ty_gho_own) x d g tid -∗
         (fields_ty tyl').(ty_gho_own) (plist_mapₛ fl ~~$ₛ x) d g tid ∗
         ((fields_ty tyl').(ty_gho_own) (plist_mapₛ fl ~~$ₛ x) d g tid -∗
           (fields_ty tyl).(ty_gho_own) x d g tid)) ∗
      (□ ∀x d g tid, (fields_ty tyl).(ty_gho_pers) x d g tid -∗
         (fields_ty tyl').(ty_gho_pers) (plist_mapₛ fl ~~$ₛ x) d g tid) ∗
      (□ ∀κ x d g tid, (fields_ty tyl).(ty_shr) κ x d g tid -∗
         (fields_ty tyl').(ty_shr) κ (plist_mapₛ fl ~~$ₛ x) d g tid)).
  Proof.
    induction 1 as [|𝔄 𝔅 𝔄l 𝔅l ty ty' tyl tyl' f fl Sub _ IH].
    - iIntros "_ !> _". iSplit; [by iApply lft_incl_refl|]. iSplit; [|iSplit].
      + iIntros "!>" (x d g tid) "_". iSplit; [done|]. by iIntros.
      + iIntros "!>" (x d g tid) "_". done.
      + iIntros "!>" (κ x d g tid) "_". done.
    - iIntros "L". iDestruct (Sub with "L") as "#Sub". iDestruct (IH with "L") as "#IH".
      iIntros "!> #E".
      iDestruct ("Sub" with "E") as "(_ & #Lft & #InOwn & #InOwnPers & #InShr)".
      iDestruct ("IH" with "E") as "(#Lft' & #InOwn' & #InOwnPers' & #InShr')".
      iSplit; [|iSplit; [|iSplit]]=>/=.
      + rewrite !lft_intersect_list_app. by iApply lft_intersect_mono.
      + iIntros "!>" ([x xs] d g tid) "[A B] /=".
        iDestruct ("InOwn" with "A") as "[A1 A2]".
        iDestruct ("InOwn'" with "B") as "[B1 B2]".
        iFrame "A1 B1". iIntros "[A3 B3]".
        iDestruct ("A2" with "A3") as "$". iApply ("B2" with "B3").
      + iIntros "!>" ([x xs] d g tid) "[A B] /=".
        iSplitL "A"; [by iApply "InOwnPers"|by iApply "InOwnPers'"].
      + iIntros "!>" (κ [x xs] d g tid) "[A B] /=".
        iSplitL "A"; [by iApply "InShr"|by iApply "InShr'"].
  Qed.

  Lemma struct_subtype {𝔄l 𝔅l} `{!TCForall Sized 𝔄l, !TCForall Sized 𝔅l} E L' L
      (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
    subtypel E L' tyl tyl' fl → subtype E L' (struct_ty L tyl) (struct_ty L tyl') (struct_mapₛ L fl).
  Proof.
    move=> Subs. iIntros "L".
    iDestruct (fields_gho_incl E L' with "L") as "#Gho"; [done|].
    iDestruct (subtypel_llctx_lookup with "L") as "#InTyl"; [done|].
    iIntros "!> #E".
    iAssert ⌜∀ i, syn_bincl (fl -2!! i)⌝%I as %Hb.
    { iSpecialize ("InTyl" with "E"). rewrite bi.pure_forall. iIntros (i).
      by iDestruct ("InTyl" $! i) as "[$ _]". }
    iSplit; [iPureIntro; apply syn_bincl_struct_map; [by apply TCForall_Forall..|done]|].
    iDestruct ("Gho" with "E") as "(Lft & #Own & #Pers & #Shr)". rewrite /gstruct_ty /=.
    iFrame "Lft". setoid_rewrite struct_mapₛ_fn. by iFrame "#".
  Qed.

  Lemma struct_eqtype {𝔄l 𝔅l} `{!TCForall Sized 𝔄l, !TCForall Sized 𝔅l} E L' L
      (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl gl :
    eqtypel E L' tyl tyl' fl gl →
    eqtype E L' (struct_ty L tyl) (struct_ty L tyl') (struct_mapₛ L fl) (struct_mapₛ L gl).
  Proof. move=> /eqtypel_subtypel[??]. by split; apply struct_subtype. Qed.

  (** A struct at another, equal, layout parameter (e.g. one computed from the sizes of
      the fields). *)
  Lemma struct_relay_eqtype {𝔄l} E L' Lay Lay' (tyl: typel 𝔄l) :
    Lay = Lay' →
    eqtype E L' (struct_ty Lay tyl) (struct_ty Lay' tyl) (struct_relayₛ Lay Lay') (struct_relayₛ Lay' Lay).
  Proof.
    intros <-. eapply eqtype_eq; [apply eqtype_refl|by apply extensₛ..].
  Qed.

  Lemma struct_outlives_E_elctx_sat {𝔄l} E L' L {u} (tyl: typel 𝔄l) κ:
    elctx_sat E L' (tyl_outlives_E tyl κ) → elctx_sat E L' (ty_outlives_E (gstruct_ty L u tyl) κ).
  Proof.
    move=> ?. eapply eq_ind; [done|]. rewrite /ty_outlives_E /=.
    elim tyl=>/= [|> IH]; [done|]. by rewrite fmap_app -IH.
  Qed.
End typing.

Global Hint Resolve struct_resolve | 5 : lrust_typing.
(* After [struct_resolve], which learns the predicates of the fields. *)
Global Hint Resolve struct_resolve_just | 10 : lrust_typing.
Global Hint Resolve struct_subtype struct_eqtype struct_outlives_E_elctx_sat : lrust_typing.
