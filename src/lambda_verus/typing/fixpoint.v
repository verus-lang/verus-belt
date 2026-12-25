From lrust.lang Require Import proofmode.
From lrust.typing Require Export lft_contexts type bool.
From lrust.typing Require Import base_type.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Import uPred.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Module fix_defs.

Section S.
  Context `{!typeG Σ} {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T}.

  Definition Tn n := Nat.iter (S n) T base.

  Lemma Tn_ty_lft_const n n' : ⊢ ty_lft (Tn n) ≡ₗ ty_lft (Tn n').
  Proof using HT.
    have Eq: ∀n, ⊢ ty_lft (Tn n) ≡ₗ ty_lft (Tn 0); last first.
    { iApply lft_equiv_trans; [|iApply lft_equiv_sym]; iApply Eq. }
    clear n n'=> n. case type_contractive_type_lft_morphism=> [> Hα ?|> Hα ?]; last first.
    { iApply lft_equiv_trans; [iApply Hα|]. iApply lft_equiv_sym. iApply Hα. }
    elim: n=> [|n IH]; [apply lft_equiv_refl|]. rewrite /Tn /=.
    iApply lft_equiv_trans; [iApply type_lft_morphism_lft_equiv_proper; iApply IH|].
    iApply lft_equiv_trans; [iApply Hα|]. iApply lft_equiv_trans.
    { iApply lft_intersect_equiv_proper; [iApply lft_equiv_refl|iApply Hα]. }
    iApply lft_equiv_trans; [|iApply lft_equiv_sym; iApply Hα].
    rewrite assoc. iApply lft_intersect_equiv_proper; [|iApply lft_equiv_refl].
    iApply lft_intersect_equiv_idemp.
  Qed.

  Lemma Tn_ty_E_const n n' :
    elctx_interp (Tn (S n)).(ty_E) ≡ elctx_interp (Tn (S n')).(ty_E).
  Proof using HT.
    have Eq: ∀n, elctx_interp (Tn (S n)).(ty_E) ≡ elctx_interp (Tn 1).(ty_E);
    [|by rewrite !Eq]. clear n n'=> n.
    case type_contractive_type_lft_morphism=> [> Hα HE|> ? HE]; last by rewrite !HE.
    elim: n; [done|]=> n IH.
    rewrite (HE (Tn (S n))) IH !HE !assoc -!persistent_sep_dup -!assoc.
    iSplit; iIntros "#H"; repeat iDestruct "H" as "[? H]"; iFrame "#".
    iApply (big_sepL_impl with "H"). iIntros "!> * _". iIntros "#?".
    iApply llftl_incl_trans; [done|]. iDestruct (Tn_ty_lft_const (S n) 0) as "[_ $]".
  Qed.
  
  (* The ownership predicates converge one step later than the sharing predicates
     (see [TypeContractive]). *)
  Lemma Tn_cauchy n i : (n ≤ i)%nat →
    (∀x d g tid, dist_later n
      ((Tn (2 + i)).(ty_gho_own) x d g tid) ((Tn (2 + n)).(ty_gho_own) x d g tid)) ∧
    (∀x d g tid, dist_later n
      ((Tn (2 + i)).(ty_gho_pers) x d g tid) ((Tn (2 + n)).(ty_gho_pers) x d g tid)) ∧
    (∀κ x d g tid,
      (Tn (2 + i)).(ty_shr) κ x d g tid ≡{n}≡ (Tn (2 + n)).(ty_shr) κ x d g tid).
  Proof using HT.
    move: i. elim: n=> /=[|n IH]=> i ?.
    - split; [|split].
      + intros. apply dist_later_0.
      + intros. apply dist_later_0.
      + apply HT=>//.
        * apply (Tn_ty_lft_const (S i) 1).
        * apply (Tn_ty_E_const i 0).
        * intros. apply dist_later_0.
        * intros. apply dist_later_0.
        * intros. apply dist_later_0.
    - case i as [|]; [lia|]. case (IH i) as [Own [Pers Shr]]; [lia|].
      have EqOwn: ∀x d g tid,
        (Tn (3 + i)).(ty_gho_own) x d g tid ≡{n}≡ (Tn (3 + n)).(ty_gho_own) x d g tid.
      { intros =>/=. apply HT.
        * apply (Tn_ty_lft_const (2 + i) (2 + n)).
        * apply (Tn_ty_E_const (S i) (S n)).
        * apply Own.
        * apply Pers.
        * apply Shr. }
      have EqPers: ∀x d g tid,
        (Tn (3 + i)).(ty_gho_pers) x d g tid ≡{n}≡ (Tn (3 + n)).(ty_gho_pers) x d g tid.
      { intros =>/=. apply HT.
        * apply (Tn_ty_lft_const (2 + i) (2 + n)).
        * apply (Tn_ty_E_const (S i) (S n)).
        * apply Own.
        * apply Pers.
        * apply Shr. }
      split; [|split].
      + intros. by apply dist_later_S.
      + intros. by apply dist_later_S.
      + intros. apply HT.
        * apply (Tn_ty_lft_const (2 + i) (2 + n)).
        * apply (Tn_ty_E_const (S i) (S n)).
        * apply Own.
        * apply Pers.
        * intros. apply dist_later_S, Shr.
  Qed.

  (* The ownership predicate, the persistent predicate and the sharing predicate. *)
  Program Definition gho_chain :=
    {| chain_car n := ((Tn (3 + n)).(ty_gho_own), (Tn (3 + n)).(ty_gho_pers),
                       (Tn (3 + n)).(ty_shr)) :
        prodO (prodO ((~~𝔄) -d> nat -d> nat -d> thread_id -d> iPropO Σ)
          ((~~𝔄) -d> nat -d> nat -d> thread_id -d> iPropO Σ))
          (lft -d> (~~𝔄) -d> nat -d> nat -d> thread_id -d> iPropO Σ) |}.
  Next Obligation.
    move=> n i Hni. split; [split|]=>/=.
    - move=> >. apply dist_later_S, (Tn_cauchy (S _)). lia.
    - move=> >. apply dist_later_S, (Tn_cauchy (S _)). lia.
    - move=> >. apply dist_S, (Tn_cauchy (S _)). lia.
  Qed.

  Program Definition Tn' n : type 𝔄 := {|
    ty_lfts := (Tn 0).(ty_lfts);  ty_E := (Tn 1).(ty_E);
    ty_gho_own := (Tn n).(ty_gho_own);  ty_gho_res := (Tn n).(ty_gho_res);  ty_gho_pers := (Tn n).(ty_gho_pers);
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr := (Tn n).(ty_shr);
  |}.
  Next Obligation. move=> >. apply ty_gho_own_depth_mono. Qed.
  Next Obligation. move=> >. apply ty_gho_pers_depth_mono. Qed.
  Next Obligation. move=> >. apply ty_gho_pers_impl. Qed.
  Next Obligation. move=> >. apply ty_shr_lft_mono. Qed.
  Next Obligation. move=> >. by apply ty_shr_depth_mono. Qed.
  Next Obligation.
    move=> n *. iIntros "#LFT #?". iApply (ty_share with "LFT"); [done..|].
    iApply llftl_incl_trans; [done|]. iDestruct (Tn_ty_lft_const n 0) as "[_ $]".
  Qed.
  Next Obligation.
    move=> n *. iIntros "#LFT #?". iApply (ty_shr_guard_proph with "LFT").
    iApply llftl_incl_trans; [done|]. iDestruct (Tn_ty_lft_const n 0) as "[_ $]".
  Qed.
  Next Obligation. move=> >. apply ty_gho_res_of_own. Qed.
  Next Obligation. move=> >. apply ty_gho_pers_of_res. Qed.
  Next Obligation.
    move=> n *. iIntros "#LFT #?". iApply (ty_share_res with "LFT"); [done..|].
    iApply llftl_incl_trans; [done|]. iDestruct (Tn_ty_lft_const n 0) as "[_ $]".
  Qed.
  Next Obligation. move=> >. apply ty_gho_pers_vtable. Qed.
  Next Obligation.
    move=> n E x d g tid G σ fv v ? Hfv Hag. iIntros "#LFT #Gκ G σ Own".
    iApply (ty_check (Tn n) with "LFT [] G σ Own"); [done|done|done|].
    iIntros (Hn). iApply (guards_transitive with "[]"); [by iApply "Gκ"|].
    iDestruct (Tn_ty_lft_const n 0) as "[_ $]".
  Qed.

  Program Definition fix_ty: type 𝔄 := {|
    ty_lfts := (Tn 0).(ty_lfts);  ty_E := (Tn 1).(ty_E);
    ty_gho_own := (compl gho_chain).1.1;  ty_gho_res := (compl gho_chain).1.1;  ty_gho_pers := (compl gho_chain).1.2;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr := (compl gho_chain).2;
  |}.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply ty_gho_own_depth_mono].
    apply limit_preserving_entails=> ??? Eq. { done. } f_equiv. { apply Eq. }
    f_equiv. { apply Eq. } f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply ty_gho_pers_depth_mono].
    apply limit_preserving_entails=> ??? Eq. { done. } f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving, _.
    apply limit_preserving_Persistent=> ??? Eq. apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply ty_gho_pers_impl].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving, _.
    apply limit_preserving_Persistent=> ??? Eq. apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply (ty_shr_lft_mono (Tn' _))].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    do 2 f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply (ty_shr_depth_mono (Tn' _))].
    apply limit_preserving_entails=> ??? Eq. { done. } f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply (ty_share (Tn' _))].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    repeat (apply Eq || f_equiv).
  Qed.
  Next Obligation.
    move=> >. apply @limit_preserving; [|move=> ?; by apply (ty_shr_guard_proph (Tn' _))].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    repeat (apply Eq || f_equiv).
  Qed.
  Next Obligation. intros. iIntros "H". iExact "H". Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply ty_gho_pers_impl].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    f_equiv; apply Eq.
  Qed.
  (* The resolved ownership is the ownership: it is borrowed, and shared. *)
  Next Obligation.
    intros E κ x d g tid G ??. apply @limit_preserving.
    { apply limit_preserving_entails; [done|]=> ??? Eq. repeat (apply Eq || f_equiv). }
    move=> n. iIntros "#LFT #Incl #Gκ G Own".
    iDestruct (ty_gho_pers_impl _ (Tn' (3 + n)) with "Own") as "#Pers".
    iMod (llftl_borrow _ κ with "LFT [Own]") as "[Bor Inh]"; [solve_ndisj|iNext; iExact "Own"|].
    iMod (ty_share (Tn' (3 + n)) with "LFT Incl Pers Gκ G Bor") as "Upd"; [done..|].
    iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">[$ $] !>". iExact "Inh".
  Qed.
  Next Obligation.
    move=> *. apply @limit_preserving; [|move=> ?; by apply (ty_gho_pers_vtable (Tn' _))].
    apply limit_preserving_entails; [done|]=> ??? Eq. f_equiv; apply Eq.
  Qed.
  Next Obligation.
    move=> E x d g tid G σ fv v ???. apply @limit_preserving;
      [|move=> ?; by apply (ty_check (Tn' _) E x d g tid G σ fv v)].
    apply limit_preserving_entails; [done|]=> ??? Eq.
    repeat (apply Eq || f_equiv).
  Qed.

  Lemma fix_ty_Tn'_dist n : fix_ty ≡{n}≡ Tn' (3 + n).
  Proof. split=>// *; apply conv_compl. Qed.
End S.
End fix_defs.

Import fix_defs.
Global Notation fix_ty := fix_ty.

Section fix_ty.
  Context `{!typeG Σ}.

  Lemma fix_unfold_fold {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T} E L :
    eqtype E L (fix_ty T) (T (fix_ty T)) idₛ idₛ.
  Proof.
    have EqOwn: ∀n vπ d tid vl, (T $ Tn T (3 + n)).(ty_gho_own) vπ d tid vl ≡
      (T $ Tn' T (3 + n)).(ty_gho_own) vπ d tid vl.
    { move=> n *. apply equiv_dist=> ?. apply HT=>//;
        [apply (Tn_ty_lft_const T (3 + n) 0)|apply (Tn_ty_E_const T (2 + n) 0)].
    }
    have EqShr: ∀n vπ d tid l, (T $ Tn T (3 + n)).(ty_gho_pers) vπ d tid l ≡
      (T $ Tn' T (3 + n)).(ty_gho_pers) vπ d tid l.
    { move=> n *. apply equiv_dist=> n'. apply HT=>//;
        [apply (Tn_ty_lft_const T (3 + n) 0)|apply (Tn_ty_E_const T (2 + n) 0)].
    }
    have EqShr2: ∀n κ vπ d tid l, (T $ Tn T (3 + n)).(ty_shr) κ vπ d tid l ≡
      (T $ Tn' T (3 + n)).(ty_shr) κ vπ d tid l.
    { move=> n *. apply equiv_dist=> n'. apply HT=>//;
        [apply (Tn_ty_lft_const T (3 + n) 0)|apply (Tn_ty_E_const T (2 + n) 0)].
    }
    have EqOwn': ∀vπ d tid vl, (fix_ty T).(ty_gho_own) vπ d tid vl ≡
      (T (fix_ty T)).(ty_gho_own) vπ d tid vl.
    { move=> *. apply equiv_dist=> n. etrans; [apply dist_S, conv_compl|].
      rewrite/= (EqOwn n). symmetry.
      case (fix_ty_Tn'_dist T n)=> [_ _ EqO EqP EqS].
      apply HT=>// *; [apply lft_equiv_refl|apply dist_dist_later, EqO
        |apply dist_dist_later, EqP]. }
    have EqShr': ∀vπ d tid l, (fix_ty T).(ty_gho_pers) vπ d tid l ≡
      (T (fix_ty T)).(ty_gho_pers) vπ d tid l.
    { move=> *. apply equiv_dist=> n. etrans; [apply dist_S, conv_compl|].
      rewrite/= (EqShr n). symmetry.
      case (fix_ty_Tn'_dist T n)=> [_ _ EqO EqP EqS].
      apply HT=>// *; [apply lft_equiv_refl|apply dist_dist_later, EqO
        |apply dist_dist_later, EqP]. }
    have EqShr2': ∀κ vπ d tid l, (fix_ty T).(ty_shr) κ vπ d tid l ≡
      (T (fix_ty T)).(ty_shr) κ vπ d tid l.
    { move=> *. apply equiv_dist=> n. etrans; [apply dist_S, conv_compl|].
      rewrite/= (EqShr2 n). symmetry.
      case (fix_ty_Tn'_dist T n)=> [_ _ EqO EqP EqS].
      apply HT=>// *; [apply lft_equiv_refl|apply dist_later_pred, dist_dist_later, EqO
        |apply dist_later_pred, dist_dist_later, EqP|apply dist_dist_later, EqS]. }
    apply eqtype_id_unfold. iIntros "*_!>_".
    iSplit.
    { case type_contractive_type_lft_morphism=> [α βs E' Hα HE'|α E' Hα HE'].
      + iApply lft_equiv_trans; [|iApply lft_equiv_sym; iApply Hα].
        iApply lft_equiv_trans; [iApply Hα|].
        iApply lft_equiv_trans; [|iApply lft_intersect_equiv_proper;
          [iApply lft_equiv_refl|iApply lft_equiv_sym; iApply Hα]].
        rewrite assoc. iApply lft_intersect_equiv_proper; [|iApply lft_equiv_refl].
        iApply lft_equiv_sym. iApply lft_intersect_equiv_idemp.
      + iApply lft_equiv_trans; [iApply Hα|iApply lft_equiv_sym; iApply Hα].
    }
    iSplit. { iModIntro. iIntros. rewrite EqOwn'. by iApply bi.equiv_iff. }
    iSplit. { iModIntro. iIntros. rewrite EqShr'. by iApply bi.equiv_iff. }
    { iModIntro. iIntros. rewrite EqShr2'. by iApply bi.equiv_iff. }
  Qed.
  Lemma fix_fold_unfold {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T} E L :
    eqtype E L (T (fix_ty T)) (fix_ty T) idₛ idₛ.
  Proof. apply eqtype_symm, fix_unfold_fold. Qed.
  Lemma fix_unfold {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T} E L :
    subtype E L (fix_ty T) (T (fix_ty T)) idₛ.
  Proof. eapply proj1, fix_unfold_fold. Qed.
  Lemma fix_fold {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T} E L :
    subtype E L (T (fix_ty T)) (fix_ty T) idₛ.
  Proof. eapply proj2, fix_unfold_fold. Qed.

  Lemma fix_ty_ne {𝔄} (T T': type 𝔄 → type 𝔄)
      `{!TypeContractive T, !NonExpansive T, !TypeContractive T'} n :
    (∀ty, T ty ≡{n}≡ T' ty) → fix_ty T ≡{n}≡ fix_ty T'.
  Proof.
    move=> Eq.
    have Eq': compl (gho_chain T) ≡{n}≡ compl (gho_chain T').
    { have Eq'': Tn T (3 + n) ≡{n}≡ Tn T' (3 + n).
      { rewrite /Tn. elim (S (3 + n)); [done|]=> ? IH. by rewrite !Nat.iter_succ IH Eq. }
      etrans; [apply conv_compl|]. etrans; [|symmetry; apply conv_compl].
      split; [split|]; repeat move=> ? /=; apply Eq''. }
    move: Eq'=> [[EqO EqP] EqS].
    split=>/=; [apply Eq|by rewrite /Tn /= (Eq base) Eq|apply EqO|apply EqP|apply EqS].
  Qed.

  Lemma fix_type_ne {𝔄 𝔅} (T : type 𝔄 → type 𝔅 → type 𝔅)
      `{!(∀ty, TypeContractive (T ty))} :
    (∀`{!TypeNonExpansive U}, TypeNonExpansive (λ ty, T ty (U ty))) →
      TypeNonExpansive (λ ty, fix_ty (T ty)).
  Proof.
    move=> HT. have Hne: ∀n, TypeNonExpansive (λ ty, Tn (T ty) n).
    { elim=> [|? IH]; [apply HT, _|apply HT, IH]. }
    split=>/=.
    - case (type_ne_type_lft_morphism (T := λ ty, Tn (T ty) 1))=>
      [α βs E Hα HE|α E Hα HE].
      + eapply (type_lft_morphism_add _ α βs E), HE=> ?.
        iApply lft_equiv_trans; [|iApply Hα]. iApply lft_equiv_sym.
        iApply (Tn_ty_lft_const _ 1 0).
      + eapply (type_lft_morphism_const _ α E), HE=> ?.
        iApply lft_equiv_trans; [|iApply Hα]. iApply lft_equiv_sym.
        iApply (Tn_ty_lft_const _ 1 0).
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
  Qed.

  Lemma fix_type_contractive {𝔄 𝔅} (T : type 𝔄 → type 𝔅 → type 𝔅)
      `{!(∀ty, TypeContractive (T ty))} :
    (∀`{!TypeContractive U}, TypeContractive (λ ty, T ty (U ty))) →
      TypeContractive (λ ty, fix_ty (T ty)).
  Proof.
    move=> HT. have Hne: ∀n, TypeContractive (λ ty, Tn (T ty) n).
    { elim=> [|? IH]; [apply HT, _|apply HT, IH]. }
    split=>/=.
    - case (type_ne_type_lft_morphism (T := λ ty, Tn (T ty) 1))=>
      [α βs E Hα HE|α E Hα HE].
      + eapply (type_lft_morphism_add _ α βs E), HE=> ?.
        iApply lft_equiv_trans; [|iApply Hα]. iApply lft_equiv_sym.
        iApply (Tn_ty_lft_const _ 1 0).
      + eapply (type_lft_morphism_const _ α E), HE=> ?.
        iApply lft_equiv_trans; [|iApply Hα]. iApply lft_equiv_sym.
        iApply (Tn_ty_lft_const _ 1 0).
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
    - move=> *. etrans; [apply conv_compl|].
      etrans; [|symmetry; apply conv_compl]. by apply Hne.
  Qed.
End fix_ty.

Section fix_ty.
  Context `{!typeG Σ} {𝔄} (T: type 𝔄 → type 𝔄) {HT: TypeContractive T}.

  Global Instance fix_copy `{!NoCell 𝔄} :
    (∀`(!Copy ty), Copy (T ty)) → Copy (fix_ty T).
  Proof.
    move=> ?. have ?: ∀n, Copy (Tn T n) by elim; apply _.
    split; rewrite /fix_ty /=.
    - exact (copy_nocell (Tn T 0)).
    - move=> >. eapply @limit_preserving; [|apply _].
      apply limit_preserving_Persistent=> ??? Eq. apply Eq.
    - move=> >. eapply @limit_preserving; [|intros; apply copy_shr].
      apply limit_preserving_entails=> ??? Eq.
      + apply Eq.
      + f_equiv. apply Eq.
  Qed.

  Global Instance fix_send :
    (∀`(!Send ty), Send (T ty)) → Send (fix_ty T).
  Proof.
    move=> ?. have ?: ∀n, Send (Tn T n) by elim; apply _. rewrite /fix_ty=> > /=.
    eapply @limit_preserving.
    + apply limit_preserving_equiv=> ??? Eq; apply Eq.
    + intros. apply send_change_tid.
  Qed.

  Global Instance fix_sync :
    (∀`(!Sync ty), Sync (T ty)) → Sync (fix_ty T).
  Proof.
    move=> ?. have ?: ∀n, Sync (Tn T n) by elim; apply _. rewrite /fix_ty=> > /=.
    eapply @limit_preserving.
      + apply limit_preserving_and; [|apply limit_preserving_and].
        * apply limit_preserving_equiv=> ??? Eq; apply Eq.
        * apply limit_preserving_equiv=> ??? Eq; apply Eq.
        * apply limit_preserving_forall=> ?.
          apply limit_preserving_equiv=> ??? Eq; apply Eq.
      + intros. apply sync_change_tid.
  Qed.

  (** The resolved ownership of [fix_ty] is its ownership (it is not computed as a limit;
      see [ty_gho_res]). *)
  Global Instance fix_res_own : ResOwn (fix_ty T).
  Proof. done. Qed.

  Lemma fix_resolve E L Φ :
    (∀ty, resolve E L ty Φ → resolve E L (T ty) Φ) → resolve E L (fix_ty T) Φ.
  Proof.
    move=> Loop. have Rslv: ∀n, resolve E L (Tn T n) Φ.
    { elim=> [|? H]; apply Loop; [apply base_resolve|apply H]. }
    rewrite /fix_ty=> > /=. eapply @limit_preserving; [|move=> ?; apply Rslv].
    apply limit_preserving_forall=> ?. 2: { done. }
    apply limit_preserving_entails; [done|]=> ??? Eq. do 9 f_equiv. apply Eq.
  Qed.
End fix_ty.

Section fix_subtyping.
  Context `{!typeG Σ}.

  Local Lemma wand_forall P (Φ: nat → iProp Σ) : (∀n, P -∗ Φ n) ⊢ (P -∗ ∀n, Φ n).
  Proof. iIntros "To P %". iApply ("To" with "P"). Qed.
  Local Lemma entails_dist_True (P Q: iProp Σ) : (P ⊢ Q) ↔ ∀n, (P → Q)%I ≡{n}≡ True%I.
  Proof. by rewrite entails_eq_True equiv_dist. Qed.

  (** The hypothesis [syn_bincl f] is needed: a subtyping implies it ([type_incl]; with
      [E = L = []], [subtype E L ty ty' f] gives [syn_bincl f]), and the step hypothesis
      cannot give it, since it holds vacuously when no subtyping along [f] exists. It is
      also what the limit needs at every step ([base_subtype]). It is syntactic, so for a
      fixpoint through a pointer (a box of the node, as [list_ty]) it holds whatever the
      map does to the elements ([syn_bincl_same]). *)
  Lemma fix_subtype {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅)
    (T : type 𝔄 → type 𝔄) `{!TypeContractive T}
    (T' : type 𝔅 → type 𝔅) `{!TypeContractive T'} E L :
    syn_bincl f → (∀ x, ξl x = ξl ((~~!ₛ) f x)) →
    (∀ty ty', subtype E L ty ty' f → subtype E L (T ty) (T' ty') f) →
    subtype E L (fix_ty T) (fix_ty T') f.
  Proof.
    move=> Hb Heq1 Loop.
    have Incl: llctx_interp L ⊢ □ (elctx_interp E -∗
      ∀n, type_incl (Tn T n) (Tn T' n) f).
    { apply wand_entails.
      rewrite intuitionistically_into_persistently -wand_forall persistently_forall.
      rewrite -wand_forall.
      apply forall_intro=> n. rewrite -intuitionistically_into_persistently.
      apply Loop. elim n=> [|??]; [apply base_subtype; done|by apply Loop].
    }
    unfold subtype.
    rewrite Incl /type_incl -!persistent_and_sep /=. apply entails_wand. do 2 f_equiv.
    (* FIXME : change the definition of limit_preserving so that it
       applies even if the limti is not computed with compl. *)
    apply and_intro; [iIntros "_"; by iPureIntro|].
    apply and_intro; [|apply and_intro; [|apply and_intro]].
    - iIntros "H". iDestruct ("H" $! 0%nat) as "(_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&_&_&$)".
  Qed.

  Lemma fix_eqtype_subtype {𝔄 𝔅} f g
    (T : type 𝔄 → type 𝔄) `{!TypeContractive T}
    (T' : type 𝔅 → type 𝔅) `{!TypeContractive T'} E L :
    (∀ty ty', eqtype E L ty ty' f g → eqtype E L (T ty) (T' ty') f g) →
    syn_bincl f → syn_bincl g →
    (∀ x, ξl x = ξl ((~~!ₛ) f x)) →
    (∀ x, ξl x = ξl ((~~!ₛ) g x)) →
    subtype E L (fix_ty T) (fix_ty T') f.
  Proof.
    move=> Loop Hb Hb' Eq1 Eq2.
    have Incl: llctx_interp L ⊢ □ (elctx_interp E -∗
      ∀n, type_incl (Tn T n) (Tn T' n) f).
    { apply wand_entails.
      rewrite intuitionistically_into_persistently -wand_forall persistently_forall.
      rewrite -wand_forall.
      apply forall_intro=> n. rewrite -intuitionistically_into_persistently.
      apply Loop. elim n=> [|??]; [apply base_eqtype|by apply Loop]; done. }
    unfold subtype.
    rewrite Incl /type_incl -!persistent_and_sep /=. apply entails_wand. do 2 f_equiv.
    apply and_intro; [iIntros "_"; by iPureIntro|].
    apply and_intro; [|apply and_intro; [|apply and_intro]].
    - iIntros "H". iDestruct ("H" $! 0%nat) as "(_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&_&$&_)".
    - apply entails_dist_True=> ?. setoid_rewrite conv_compl=>/=.
      apply entails_dist_True. iIntros "H". iDestruct ("H" $! _) as "(_&_&_&_&$)".
  Qed.

  Lemma fix_eqtype {𝔄 𝔅} f g
    (T: type 𝔄 → type 𝔄) `{!TypeContractive T}
    (T': type 𝔅 → type 𝔅) `{!TypeContractive T'} E L :
    (∀ty ty', eqtype E L ty ty' f g → eqtype E L (T ty) (T' ty') f g) →
    syn_bincl f → syn_bincl g →
    (∀ x, ξl x = ξl ((~~!ₛ) f x)) →
    (∀ x, ξl x = ξl ((~~!ₛ) g x)) →
    eqtype E L (fix_ty T) (fix_ty T') f g.
  Proof.
    move=> Loop.
    have ?: ∀ty' ty, eqtype E L ty' ty g f → eqtype E L (T' ty') (T ty) g f.
    { move=> ??[??]. split; apply Loop; by split. }
    split; by eapply fix_eqtype_subtype.
  Qed.

  Lemma fix_subtype_l {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) ty T `{!TypeContractive T} E L :
    subtype E L ty (T (fix_ty T)) f → subtype E L ty (fix_ty T) f.
  Proof.
    move=> ?. eapply (subtype_trans _ _ _ _ idₛ); [done|]. apply fix_fold.
  Qed.
  Lemma fix_subtype_r {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) ty T `{!TypeContractive T} E L :
    subtype E L (T (fix_ty T)) ty f → subtype E L (fix_ty T) ty f.
  Proof.
    move=> ?. eapply (subtype_trans _ _ _ idₛ); [|done]. apply fix_unfold.
  Qed.
  Lemma fix_eqtype_l {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) g ty T `{!TypeContractive T} E L :
    eqtype E L ty (T (fix_ty T)) f g → eqtype E L ty (fix_ty T) f g.
  Proof.
    move=> ?. eapply (eqtype_trans _ _ _ _ _ idₛ idₛ); [done|]. apply fix_fold_unfold.
  Qed.
  Lemma fix_eqtype_r {𝔄 𝔅} (f: 𝔄 →ₛ 𝔅) g ty T `{!TypeContractive T} E L :
    eqtype E L (T (fix_ty T)) ty f g → eqtype E L (fix_ty T) ty f g.
  Proof.
    move=> ?. eapply (eqtype_trans _ _ _ idₛ idₛ); [|done]. apply fix_unfold_fold.
  Qed.
End fix_subtyping.

Global Hint Resolve fix_subtype_l fix_subtype_r fix_eqtype_l fix_eqtype_r | 100
  : lrust_typing.
