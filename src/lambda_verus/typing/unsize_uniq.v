From iris.proofmode Require Import proofmode.
From lrust.prophecy Require Import pbrel.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export unsize slice_uniq uniq_bor.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout pbrel_nodes
  value_ctx int gmb_cells.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * Unsizing a unique borrow

[UnsizeUniq ty ty' n f g fπ gπ] ([design_docs/layout-meta-and-slices.md], §13.6): an [Unsize ty ty' n f] with the way back for
the final value of the old borrow: [g d y] is the value of [ty] of a value [y] of [ty'] of
length [n] (with the default [d] for the other lengths), and [gπ], [fπ] are the same on the
prophetic values, at the metadata [PMLen n] ([sem_pmeta]). [type_unsize_uniq_gen_instr]: a
unique borrow of [ty] gives one of [ty'], and the final value of the old one is that of the new
one, converted back by [fπ]. The prophecy variable of the new borrow is constrained to the
metadata [PMLen n] ([design_docs/constrained-prophecies.md]), so the final value of the new
borrow has the length [n] (as an observation), and the default [d] plays no role in the
statement. The slice rule [type_unsize_uniq_instr] is its [unsize_array] instance;
[unsize_tail_uniq] unsizes the last field of a struct with a tail. *)

Implicit Type 𝔄 𝔅: syn_type.

Class UnsizeUniq `{!typeG Σ} {𝔄 𝔄'} (ty: type 𝔄) (ty': type 𝔄') (n: nat) (f: ~~𝔄 → ~~𝔄')
    (g: ~~𝔄 → ~~𝔄' → ~~𝔄) (fπ: 𝔄 → 𝔄') (gπ: 𝔄 → 𝔄' → 𝔄) : Prop := {
  unsize_uniq_base : Unsize ty ty' n f;
  unsize_set d y : syn_pmeta y = PMLen n → f (g d y) = y;
  unsize_set_vπ d y π : syn_pmeta y = PMLen n → vπ (g d y) π = gπ (vπ d π) (vπ y π);
  unsize_setπ_full d d' y : sem_pmeta y = PMLen n → gπ d y = gπ d' y;
  unsize_setπ_back d y : sem_pmeta y = PMLen n → fπ (gπ d y) = y;
  (* The bytes related to an unsized value of length [n] are related to the value set back
     (see [design_docs/byte-prophecies.md]); [x] witnesses the inhabitation. *)
  unsize_pbrel (x: ~~𝔄) d y bs : sem_pmeta y = PMLen n → pbrel y bs → pbrel (gπ d y) bs;
}.
Global Existing Instance unsize_uniq_base.

Section unsize_uniq.
  Context `{!typeG Σ}.

  Global Instance unsize_array_uniq {𝔄} `{!Sized 𝔄} n `{!ArrayLen n} (ty: type 𝔄) :
    UnsizeUniq (array_ty n ty) (slice_ty ty) n array_to_list (parray_set n) parray_to_list
      (parray_set n).
  Proof.
    split; [apply _|..].
    - intros d y [= Hl]. by rewrite array_to_list_parray parray_to_list_set.
    - intros d y π [= Hl]. by apply parray_set_vπ.
    - intros d d' y [= Hl]. by apply parray_set_full.
    - intros d y [= Hl]. by apply parray_to_list_set.
    - intros _ d y bs [= Hl] Hb. apply pbrel_array_of_slice. by rewrite parray_to_list_set.
  Qed.

  Global Instance unsize_tail_uniq {𝔄l 𝔄 𝔄'} L (tyl: typel 𝔄l) (ty: type 𝔄) (ty': type 𝔄') n f
      g fπ gπ :
    UnsizeUniq ty ty' n f g fπ gπ →
    UnsizeUniq (tstruct_ty L (tyl h++ +[ty])) (tstruct_ty L (tyl h++ +[ty'])) n (plast_map f)
      (λ d y, psnoc (psepl y) (g (plast d) (plast y))) (plast_map fπ)
      (λ d y, psnoc (psepl y) (gπ (plast d) (plast y))).
  Proof.
    intros Hu. have ? := unsize_uniq_base (UnsizeUniq:=Hu). split; [apply _|..].
    - intros d y Hm. rewrite syn_pmeta_tstruct in Hm.
      by rewrite /plast_map psepl_psnoc plast_psnoc unsize_set // psnoc_sep.
    - intros d y π Hm. rewrite syn_pmeta_tstruct in Hm. rewrite /= pmap_psnoc.
      rewrite psepl_pmap !plast_pmap. f_equal. by apply unsize_set_vπ.
    - intros d d' y Hp. rewrite sem_pmeta_tstruct in Hp. f_equal. by apply unsize_setπ_full.
    - intros d y Hp. rewrite sem_pmeta_tstruct in Hp.
      by rewrite /plast_map psepl_psnoc plast_psnoc unsize_setπ_back // psnoc_sep.
    - intros x d y bs Hp Hb. rewrite sem_pmeta_tstruct in Hp. rewrite -(psnoc_sep y) in Hb.
      have Hs := unsize_sized (unsize_uniq_base (UnsizeUniq:=Hu)).
      have Hk' : syn_kind 𝔄' = MKLen.
      { by rewrite -(syn_kind_pmeta (f (plast x))) (unsize_pmeta (Unsize:=unsize_uniq_base (UnsizeUniq:=Hu))). }
      apply (pbrel_tstruct_tail _ _ _ _ _ _ (plast y));
        [first [by apply syn_sized_nodyn|by apply syn_kind_nodyn; rewrite Hk']..| |
         intros b Hb'; by apply (unsize_pbrel (plast x))|done].
      have Hv := unsize_vmty (Unsize:=unsize_uniq_base (UnsizeUniq:=Hu)) (plast x).
      rewrite /syn_vmty unsize_pmeta in Hv. rewrite Hp Hv lm_vmty_sized //.
  Qed.

  (** Unsizing a unique borrow: the old borrow is resolved to the value of [ty] of the final
      value of the new one, which has the length [n] (the constraint of its prophecy
      variable). The lifetimes of [ty] must include those of [ty'] (an array of no element has
      none of the lifetimes of its element). *)
  Lemma type_unsize_uniq_gen_instr {𝔄 𝔄'} κ (ty: type 𝔄) (ty': type 𝔄') n f g fπ gπ
      `{!UnsizeUniq ty ty' n f g fπ gπ} p E L I :
    lctx_lft_alive E L κ → lctx_lft_incl E L (ty_lft ty) (ty_lft ty') →
    typed_instr E L I +[p ◁ᵥ &uniq{κ} ty]
      (BinOp (ConstructWideOp (syn_ptr_type (uniq_borₛ 𝔄'))) p (MLit (VInt (Z.of_nat n))))
      (λ v, +[v ◁ᵥ &uniq{κ} ty'])
      (λ post '-[a], λ mask π, ∀ b: ~~(uniq_borₛ 𝔄'),
        uniq_bor_current b = f (uniq_bor_current a) →
        fπ (uniq_bor_future a π) = uniq_bor_future b π →
        post -[b] mask π).
  Proof.
    have Hu : Unsize ty ty' n f by apply _.
    have ? : Sized 𝔄 by eapply unsize_sized; apply _.
    iIntros (Alv Hlt tid post mask iκs [[[[[[l x₀] ξi] d] g'] idx] []])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ [p _] #Obs".
    iDestruct (Alv with "LCNT L E") as "#Alv". iDestruct (Hlt with "L E") as "#Hlt".
    iDestruct (tctx_val_elim with "p") as (vp Hp w D [-> Hw]) "[#⧖ Uniq]".
    rewrite -ty_val_eq in Hw. apply syn_val_uniq_bor in Hw as [-> _].
    iDestruct "Uniq" as "(#Incl & %Hvv & #Vp & [%Hle1 %Hle2] & Body)".
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    iApply wp_fupd.
    iApply (wp_cumulative_time_receipt2 with "TIME"); [done|]. iIntros "⧗".
    cbn [of_val].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γ)
      "(H1 & H2 & #Ghalf & #Gκ & #Halfback)"; [solve_ndisj|].
    change 2 with (1 + 1). iDestruct "⧗" as "(⧗ & _)".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "(_ & £)";
      [solve_ndisj|].
    iDestruct (lc_weaken (1 + S D) with "£") as "[£ £c]"; [rewrite /advance_credits; nia|].
    set fv := λ ys: ~~𝔄', g x₀ ys.
    set fp := λ ys: 𝔄', gπ (vπ x₀ inhabitant) ys.
    pose (RB := (λ w' w, ⌜w = w' ∧ ∀ y, ty'.(ty_fval) y = Some w' → syn_pmeta y = PMLen n⌝%I)
      : FValue → FValue → iProp Σ).
    iMod (uniq_body_transform_dep ty ty' x₀ (f x₀) d g' ξi idx
      κ tid l l _ _ fv fp (λ bs, bs) (λ d g, (d, g)) RB with "LFT PROPH UNIQ Hlt [£] Gκ H1 Body")
      as (ζi ζidx) "(#Obs2 & #ObsL & Body & H1)"; [solve_ndisj| | |].
    { intros v bs Hm Hb. rewrite unsize_pmeta in Hm. by apply (unsize_pbrel x₀). }
    { iIntros (G' ?) "#G'κ G' P".
      iMod (uniq_payload_force with "[] G' £ P") as "($ & #⧖' & Gho & Pt)";
        [rewrite /lazyE; solve_ndisj| |].
      { iApply (guards_transitive with "G'κ Incl"). }
      iModIntro. iSplitL "Gho Pt".
      { iNext. iApply (uniq_payload_intro with "⧖' [Gho] [Pt]").
        - by rewrite unsize_gho_own.
        - by rewrite /rbytes (unsize_vbytes_own ty ty' n f) -/(cbytes _ _ _) -rbytes_sized. }
      iSplitR; [by iIntros (??) "$"|]. iSplitR.
      - iIntros (w' fbs') "(%y & %Hy & %Hpm & B)". iModIntro.
        have Hlen : syn_pmeta y = PMLen n by rewrite Hpm unsize_pmeta.
        iExists w'. iSplitL.
        + iExists (g x₀ y). iSplit.
          { iPureIntro. have Hs := unsize_set (ty:=ty) (ty':=ty') (fπ:=fπ) (gπ:=gπ) x₀ y Hlen.
            rewrite -ty_fval_eq -Hs (unsize_fval (ty:=ty) (ty':=ty')) in Hy.
            by rewrite -ty_fval_eq. }
          iSplit; [iPureIntro; apply syn_pmeta_eq_sized|].
          by rewrite vbytes_frz_sized -(unsize_vbytes_frz ty ty' n f)
            (unsize_set (ty:=ty) (ty':=ty') (fπ:=fπ) (gπ:=gπ)).
        + iPureIntro. split; [done|]. intros y' Hy'.
          have := ty_pmeta_fval _ _ _ _ Hy Hy'. by intros <-.
      - iIntros (y1 d1 g1 w' w Hy1 _) "[-> %HRB] Gho". iModIntro.
        have Hlen := HRB y1 Hy1.
        iSplit.
        { iPureIntro. have Hs := unsize_set (ty:=ty) (ty':=ty') (fπ:=fπ) (gπ:=gπ) x₀ y1 Hlen.
          rewrite -ty_fval_eq -Hs (unsize_fval (ty:=ty) (ty':=ty')) in Hy1.
          by rewrite -ty_fval_eq. }
        iSplit.
        { iPureIntro. intros π. rewrite /fv /fp unsize_set_vπ //.
          apply unsize_setπ_full. by rewrite sem_pmeta_vπ. }
        iSplit.
        { iPureIntro. exists fπ. intros π.
          rewrite /= /fp unsize_setπ_back //. by rewrite sem_pmeta_vπ. }
        rewrite /fv -(unsize_gho_own (ty:=ty) (ty':=ty'))
          (unsize_set (ty:=ty) (ty':=ty') (fπ:=fπ) (gπ:=gπ)) //. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    (* The check of the constructed pointer, from the law of [&uniq{κ} ty']. *)
    have Hvs : ty_vvalid ty' l (f x₀).
    { apply (unsize_vvalid ty ty' n f). by rewrite -(ty_vvalid_sized _ _ x₀). }
    set y := (l, f x₀, ζi, d, g', ζidx).
    have Hval : (uniq_ty κ ty').(ty_val) y = Some (VWPtr l (VMLen (Z.of_nat n))).
    { rewrite -ty_val_eq. change (ptr_val l (syn_pmeta (f x₀)) = Some (VWPtr l (VMLen (Z.of_nat n)))).
      have := ptr_val_vvalid ty' l (f x₀) Hvs. by rewrite unsize_pmeta. }
    iAssert ((uniq_ty κ ty').(ty_gho_own) y D D tid)%I with "[Body]" as "Own'".
    { iFrame "Body". iSplit; [|iSplit; [done|iSplit; [by rewrite (unsize_vptr_ok ty ty' n f)|iPureIntro; lia]]].
      iApply (llftl_incl_trans with "Incl Hlt"). }
    iApply (wp_wand with "[£c Own']").
    { iApply (wp_construct_wide_ty (uniq_ty κ ty') _ _ y D D tid True%I
        with "LFT [] [//] £c Own'"); [solve_ndisj|done|exact Hval|done|].
      iIntros (H). exfalso. by apply H. }
    iIntros (v) "(-> & _ & Own')". iFrame "L".
    iModIntro. iExists -[y]. iSplitR "Obs"; last first.
    { iCombine "Obs Obs2 ObsL" as "Obs3". iApply (proph_obs_impl with "Obs3").
      intros π [Hpost [Ho Hl]]. apply Hpost; [done|]. rewrite /uniq_bor_future /= Ho /fp.
      apply unsize_setπ_back. by rewrite Hl unsize_pmeta. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D. by iFrame "⧖ Own'".
  Qed.

  (** The slice rule: the [unsize_array_uniq] instance. *)
  Lemma type_unsize_uniq_instr {𝔄} `{!Sized 𝔄} κ n `{!ArrayLen n} (ty: type 𝔄) p E L I :
    lctx_lft_alive E L κ → lctx_lft_incl E L (ty_lft (array_ty n ty)) (ty_lft ty) →
    typed_instr E L I +[p ◁ᵥ &uniq{κ} (array_ty n ty)]
      (BinOp (ConstructWideOp (syn_ptr_type (uniq_borₛ (sliceₛ 𝔄)))) p (MLit (VInt (Z.of_nat n))))
      (λ v, +[v ◁ᵥ &uniq{κ} (slice_ty ty)])
      (λ post '-[a], λ mask π, ∀ b: ~~(uniq_borₛ (sliceₛ 𝔄)),
        uniq_bor_current b = array_to_list (uniq_bor_current a) →
        parray_to_list (uniq_bor_future a π) = uniq_bor_future b π →
        post -[b] mask π).
  Proof.
    intros. by apply (type_unsize_uniq_gen_instr κ (array_ty n ty) (slice_ty ty) n array_to_list
      (parray_set n) parray_to_list (parray_set n)).
  Qed.
End unsize_uniq.
