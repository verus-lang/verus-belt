From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts bytes_layout.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type.
From guarding Require Import guard tactics guard_later_pers.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

(** * Unions

[union_ty UL tyl : type (unionₛ UL 𝔄l)] is a union with fields of types [tyl], laid out by the
explicit union layout [UL] ([design_docs/unions.md], §4). Its value [(cs, os)] is the chunks
[cs] (the user's fancy bytes) and an optional value [os -!! i] per field: the [Some]
entries are the valid fields. The relation between the chunks and the [Some] entries is in
[syn_val] ([union_val]: each [Some] entry is the value that the chunks decode to at its
field). The ownership of a union is the ownership of its [Some] entries at their types (the
bytes belong to the parent, as for every type), and so is its sharing predicate.

As for structs ([fields_cons_ty]), [union_ty] is built field by field: [unil_ty UL] has no
field, and [ucons_ty UL ty U] adds a first field of type [ty] to the union type [U] (at the
same layout: the layout only determines the bytes, which are those of the syntactic
type). *)

Implicit Type 𝔄 𝔅 ℭ 𝔇: syn_type.

Section oprop.
  Context {PROP : bi} {A : Type}.

  (** The proposition of an optional entry: [P y] for [Some y], [True] for [None]. *)
  Definition oprop (P : A → PROP) (o : option A) : PROP :=
    match o with Some y => P y | None => True end.

  Global Instance oprop_persistent P o : (∀ y, Persistent (P y)) → Persistent (oprop P o).
  Proof. destruct o; apply _. Qed.

  Global Instance oprop_ne n : Proper (pointwise_relation _ (dist n) ==> eq ==> dist n) oprop.
  Proof. intros P Q HPQ o ? <-. destruct o; [apply HPQ|done]. Qed.

  Global Instance oprop_proper : Proper (pointwise_relation _ (≡) ==> eq ==> (≡)) oprop.
  Proof. intros P Q HPQ o ? <-. destruct o; [apply HPQ|done]. Qed.
End oprop.

Section union.
  Context `{!typeG Σ}.

  Program Definition unil_ty (UL: union_layout) : type (unionₛ UL []) :=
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

  Program Definition ucons_ty {𝔄 𝔄l} (UL: union_layout) (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l))
      : type (unionₛ UL (𝔄 :: 𝔄l)) := {|
    ty_lfts := ty.(ty_lfts) ++ ty'.(ty_lfts);
    ty_E := ty.(ty_E) ++ ty'.(ty_E);
    ty_gho_own x d g tid := oprop (λ y, ty.(ty_gho_own) y d g tid) (phd x.2) ∗
      ty'.(ty_gho_own) (x.1, ptl x.2) d g tid;
    ty_gho_res x d g tid := oprop (λ y, ty.(ty_gho_res) y d g tid) (phd x.2) ∗
      ty'.(ty_gho_res) (x.1, ptl x.2) d g tid;
    ty_gho_pers x d g tid := oprop (λ y, ty.(ty_gho_pers) y d g tid) (phd x.2) ∗
      ty'.(ty_gho_pers) (x.1, ptl x.2) d g tid;
    ty_meta := syn_meta _; ty_val := syn_val; ty_meta_eq := eq_refl; ty_val_eq _ := eq_refl;
    ty_fval := syn_fval; ty_fval_eq _ := eq_refl;
    ty_shr κ x d g tid := oprop (λ y, ty.(ty_shr) κ y d g tid) (phd x.2) ∗
      ty'.(ty_shr) κ (x.1, ptl x.2) d g tid;
  |}%I.
  Next Obligation.
    intros ? ? UL ty ty' d g d' g' [cs [o os]] tid ??. rewrite /=. iIntros "[A B]".
    iDestruct ((ty_gho_own_depth_mono _ d g d' g') with "B") as "[B B']"; trivial.
    destruct o as [y|]; rewrite /=.
    - iDestruct ((ty_gho_own_depth_mono _ d g d' g') with "A") as "[A A']"; trivial.
      iFrame. iIntros "[x y]". iDestruct ("A'" with "x") as "$". iApply ("B'" with "y").
    - iFrame. iIntros "[_ y]". iDestruct ("B'" with "y") as "$"; try done.
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' d g d' g' [cs [o os]] tid ??. rewrite /=. iIntros "[A B]".
    iDestruct ((ty_gho_pers_depth_mono _ d g d' g') with "B") as "$"; trivial.
    destruct o as [y|]; rewrite /=; [|done].
    by iApply ((ty_gho_pers_depth_mono _ d g d' g') with "A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' [cs [o os]] d g tid. rewrite /=. iIntros "[A B]".
    iDestruct (ty_gho_pers_impl with "B") as "#$".
    destruct o as [y|]; rewrite /=; [|done]. iApply (ty_gho_pers_impl with "A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' κ κ' [cs [o os]] n d g tid. rewrite /=. iIntros "#Incl [A B]".
    iSplitL "A"; [|iApply (ty_shr_lft_mono ty' with "Incl B")].
    destruct o as [y|]; rewrite /=; [|done]. iApply (ty_shr_lft_mono ty with "Incl A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' κ d g d' g' [cs [o os]] tid ??. rewrite /=. iIntros "[A B]".
    iSplitL "A"; [|by iApply (ty_shr_depth_mono ty' with "B")].
    destruct o as [y|]; rewrite /=; [|done]. by iApply (ty_shr_depth_mono ty with "A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' E κ [cs [o os]] d g tid G ??. rewrite /=.
    iIntros "#LFT #Incl [P1 P2] #Gκ G Bor".
    rewrite lft_intersect_list_app.
    iAssert (κ ⊑ ty_lft ty)%I as "#Incl1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iAssert (κ ⊑ ty_lft ty')%I as "#Incl2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iMod (llftl_sep_split with "LFT Bor") as "[B1 B2]"; [solve_ndisj|].
    iApply (share_par with "Gκ G [P1 B1] [P2 B2]"); [solve_ndisj|..].
    - iIntros (W ?) "#Wκ W". destruct o as [y|]; rewrite /=.
      + by iApply (ty_share with "LFT Incl1 P1 Wκ W B1").
      + iFrame. iModIntro. iApply step_fupdN_intro; [done|]. by iApply bi.laterN_intro.
    - iIntros (W ?) "#Wκ W". by iApply (ty_share with "LFT Incl2 P2 Wκ W B2").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' κ [cs [o os]] n d g tid R. rewrite /=.
    iIntros "#LFT #Incl [S1 S2]". rewrite lft_intersect_list_app.
    iDestruct (ty_shr_guard_proph ty' _ ((cs, os) : ~~(unionₛ UL 𝔄l)) n _ _ _ R with "LFT [] S2")
      as "G2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    destruct o as [y|]; rewrite /=.
    - iDestruct (ty_shr_guard_proph _ _ _ n _ _ _ R with "LFT [] S1") as "G1".
      { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
      iApply (proph_grd_laterN_pair _ _ _ _
        (λ a (b: _ * plist _ _), (b.1, Some a -:: b.2)) with "G1 G2"). done.
    - iApply (proph_grd_laterN_map _ _ _ _
        (λ (b: _ * plist _ _), (b.1, None -:: b.2)) with "G2"). done.
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' [cs [o os]] d g tid. rewrite /=. iIntros "[A B]".
    iSplitL "A"; [|iApply (ty_gho_res_of_own ty' with "B")].
    destruct o as [y|]; rewrite /=; [|done]. iApply (ty_gho_res_of_own ty with "A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' [cs [o os]] d g tid. rewrite /=. iIntros "[A B]".
    iSplitL "A"; [|iApply (ty_gho_pers_of_res ty' with "B")].
    destruct o as [y|]; rewrite /=; [|done]. iApply (ty_gho_pers_of_res ty with "A").
  Qed.
  Next Obligation.
    intros ? ? UL ty ty' E κ [cs [o os]] d g tid G ??. rewrite /=.
    iIntros "#LFT #Incl #Gκ G [R1 R2]".
    rewrite lft_intersect_list_app.
    iAssert (κ ⊑ ty_lft ty)%I as "#Incl1".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_l. }
    iAssert (κ ⊑ ty_lft ty')%I as "#Incl2".
    { iApply (llftl_incl_trans with "Incl"). iApply llftl_intersect_incl_r. }
    iMod (share_par _ _ _ _
      (oprop (λ y, ty.(ty_shr) κ y d g tid) o ∗
        ([†κ] ={↑Nllft}=∗ ▷ oprop (λ y, ty.(ty_gho_res) y d g tid) o))%I
      with "Gκ G [R1] [R2]") as "Upd"; [solve_ndisj|..].
    - iIntros (W ?) "#Wκ W". destruct o as [y|]; rewrite /=.
      + by iApply (ty_share_res with "LFT Incl1 Wκ W R1").
      + iFrame. iModIntro. iApply step_fupdN_intro; [done|]. iApply bi.laterN_intro.
        iModIntro. by iIntros "_ !> !>".
    - iIntros (W ?) "#Wκ W". by iApply (ty_share_res with "LFT Incl2 Wκ W R2").
    - iModIntro. iApply (step_fupdN_wand with "Upd"). iIntros ">($ & [$ I1] & [$ I2]) !>".
      iIntros "#†". iMod ("I1" with "†") as "R1". iMod ("I2" with "†") as "R2".
      iModIntro. iNext. iFrame.
  Qed.
  Next Obligation. solve_vtable_nil. Qed.
  Next Obligation. solve_ty_check_triv. Qed.

  Global Instance ucons_ty_ne {𝔄 𝔄l} UL : NonExpansive2 (@ucons_ty 𝔄 𝔄l UL).
  Proof. solve_ne_type. Qed.

  Fixpoint union_ty {𝔄l} (UL: union_layout) (tyl: typel 𝔄l) : type (unionₛ UL 𝔄l) :=
    match tyl in hlist _ 𝔄l return type (unionₛ UL 𝔄l) with
    | +[] => unil_ty UL
    | ty +:: tyl' => ucons_ty UL ty (union_ty UL tyl')
    end.

  Global Instance union_ty_ne {𝔄l} UL : NonExpansive (@union_ty 𝔄l UL).
  Proof. move=> ???. elim; [done|]=> */=. by f_equiv. Qed.

  Lemma union_ty_lfts {𝔄l} UL (tyl: typel 𝔄l) : ty_lfts (union_ty UL tyl) = tyl_lfts tyl.
  Proof.
    rewrite /tyl_lfts. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. by rewrite /= IH.
  Qed.

End union.

Section union_instances.
  Context `{!typeG Σ}.

  Global Instance ucons_copy {𝔄 𝔄l} UL (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l)) :
    Copy ty → Copy ty' → Copy (ucons_ty UL ty ty').
  Proof.
    move=> C1 C2. split.
    - rewrite /NoCell /=. apply andb_True. split; [exact (@copy_nocell _ _ _ ty C1)|exact (@copy_nocell _ _ _ ty' C2)].
    - intros. unfold ty_gho_own, ucons_ty. typeclasses eauto.
    - intros κ [cs [o os]] d g tid. rewrite /=. iIntros "[S1 S2]".
      iDestruct (copy_shr with "S2") as "#G2".
      destruct o as [y|]; rewrite /=.
      + iDestruct (copy_shr with "S1") as "#G1". by iApply (guards_sep_pers with "G1 G2").
      + iApply (guards_sep_pers with "[] G2"). iApply guards_true.
  Qed.

  Global Instance unil_copy UL : Copy (unil_ty UL).
  Proof. split. - done. - by apply _. - intros. iIntros. iApply guards_true. Qed.

  (** A union is [Copy] when all its fields are (U-7). *)
  Global Instance union_copy {𝔄l} UL (tyl: typel 𝔄l) : ListCopy tyl → Copy (union_ty UL tyl).
  Proof. elim; apply _. Qed.

  Global Instance ucons_send {𝔄 𝔄l} UL (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l)) :
    Send ty → Send ty' → Send (ucons_ty UL ty ty').
  Proof.
    move=> S1 S2 tid tid' [cs [o os]] d g /=. f_equiv; [|apply S2].
    destruct o; [apply S1|done].
  Qed.

  Global Instance unil_send UL : Send (unil_ty UL).
  Proof. done. Qed.

  Global Instance union_send {𝔄l} UL (tyl: typel 𝔄l) : ListSend tyl → Send (union_ty UL tyl).
  Proof. elim; apply _. Qed.

  Global Instance ucons_sync {𝔄 𝔄l} UL (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l)) :
    Sync ty → Sync ty' → Sync (ucons_ty UL ty ty').
  Proof.
    intros S1 S2 tid tid' [cs [o os]] d g.
    destruct (S2 tid tid' (cs, os) d g) as [S2g [S2gp S2s]].
    destruct o as [y|]; rewrite /=.
    - destruct (S1 tid tid' y d g) as [S1g [S1gp S1s]].
      split; [|split]; [f_equiv; trivial|f_equiv; trivial|move=> ?; f_equiv; trivial].
    - split; [|split]; [f_equiv; trivial|f_equiv; trivial|move=> ?; f_equiv; trivial].
  Qed.

  Global Instance unil_sync UL : Sync (unil_ty UL).
  Proof. intros. split; [|split]; trivial. Qed.

  Global Instance union_sync {𝔄l} UL (tyl: typel 𝔄l) : ListSync tyl → Sync (union_ty UL tyl).
  Proof. elim; apply _. Qed.
End union_instances.


(** Replacing the entry [i] of a [plist]. *)
Fixpoint pset {A} {F: A → Type} {Xl: list A} : plist F Xl → ∀ i, F (Xl !!ₗ i) → plist F Xl :=
  match Xl return plist F Xl → ∀ i : fin (length Xl), F (Xl !!ₗ i) → plist F Xl with
  | [] => λ _, fin_0_inv _
  | X :: Xl' => λ xl, fin_S_inv (λ i, F ((X :: Xl') !!ₗ i) → plist F (X :: Xl'))
      (λ x, x -:: ptl xl) (λ j x, phd xl -:: @pset A F Xl' (ptl xl) j x)
  end.

Lemma pset_lookup {A} {F: A → Type} {Xl: list A} (xl: plist F Xl) i x : pset xl i x -!! i = x.
Proof.
  induction Xl as [|X Xl IH] in xl, i, x |- *; [inv_fin i|]. destruct xl as [x0 xl].
  inv_fin i; [done|]. intros j x. apply IH.
Qed.

Lemma pset_lookup_id {A} {F: A → Type} {Xl: list A} (xl: plist F Xl) i : pset xl i (xl -!! i) = xl.
Proof.
  induction Xl as [|X Xl IH] in xl, i |- *; [inv_fin i|]. destruct xl as [x0 xl].
  inv_fin i; [done|]. intros j. by rewrite /= IH.
Qed.

(** The value of the field [i] of a union ([w] if the entry is [None]), and the union whose
    entry [i] is set to [Some y], the other entries being kept (the value of the field [i] of
    an unfolded union, [PUnionF] in [typing/lpath.v]). *)
Definition union_get {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) (w: ~~(𝔄l !!ₗ i))
    : ~~(𝔄l !!ₗ i) :=
  default w (x.2 -!! i).
Definition union_put {UL 𝔄l} (i: fin (length 𝔄l)) (x: ~~(unionₛ UL 𝔄l)) (y: ~~(𝔄l !!ₗ i))
    : ~~(unionₛ UL 𝔄l) :=
  (x.1, pset x.2 i (Some y)).
Global Arguments union_get : simpl never.
Global Arguments union_put : simpl never.

Lemma union_put_lookup {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) y : (union_put i x y).2 -!! i = Some y.
Proof. rewrite /union_put /=. apply (pset_lookup (F:=λ 𝔄, option (~~𝔄))). Qed.

Lemma union_get_put {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) y w : union_get i (union_put i x y) w = y.
Proof. by rewrite /union_get union_put_lookup. Qed.

Lemma union_put_get {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) y w :
  x.2 -!! i = Some y → union_put i x (union_get i x w) = x.
Proof.
  intros Hy. rewrite /union_put /union_get Hy /= -Hy pset_lookup_id. by destruct x.
Qed.

Lemma union_get_Some {UL 𝔄l} i (x: ~~(unionₛ UL 𝔄l)) y w : x.2 -!! i = Some y → union_get i x w = y.
Proof. by rewrite /union_get => ->. Qed.

(** A union has no cells if none of its fields has. *)
Global Instance union_nocell UL 𝔄l : NoCellL 𝔄l → NoCell (unionₛ UL 𝔄l).
Proof. done. Qed.

Section union_val.
  Context `{!typeG Σ}.

  Lemma union_ty_own_pnone {𝔄l} UL (tyl: typel 𝔄l) cs d g tid :
    ⊢ (union_ty UL tyl).(ty_gho_own) (cs, pnone 𝔄l) d g tid.
  Proof. induction tyl as [|𝔄 𝔄l ty tyl IH]; [done|]. rewrite /=. by iSplit. Qed.

  Lemma union_ty_own_ponly {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) cs a d g tid :
    (tyl +!! i).(ty_gho_own) a d g tid ⊢ (union_ty UL tyl).(ty_gho_own) (cs, ponly i (Some a)) d g tid.
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH]; [inv_fin i|]. inv_fin i.
    - intros a. rewrite /=. iIntros "$". iApply union_ty_own_pnone.
    - intros j a. rewrite /=. iIntros "H". iSplit; [done|]. by iApply IH.
  Qed.

  (** The sharing predicate of a union gives that of each of its entries. *)
  Lemma union_ty_shr_lookup {𝔄l} UL (tyl: typel 𝔄l) (i: fin (length 𝔄l)) κ x d g tid :
    (union_ty UL tyl).(ty_shr) κ x d g tid ⊢
      oprop (λ y, (tyl +!! i).(ty_shr) κ y d g tid) (x.2 -!! i).
  Proof.
    induction tyl as [|𝔄 𝔄l ty tyl IH] in i, x |- *; [inv_fin i|].
    destruct x as [cs [o os]]. inv_fin i; [by iIntros "[$ _]"|].
    intros j. iIntros "[_ H]". iApply (IH j (cs, os) with "H").
  Qed.

End union_val.

Section union_resolve.
  Context `{!typeG Σ}.

  (** Resolving a union resolves its [Some] entries (Rust never drops union fields: this
      is a spec action). *)
  Lemma ucons_resolve {𝔄 𝔄l} UL (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l)) Φ Φ' E L' :
    resolve E L' ty Φ → resolve E L' ty' Φ' →
    resolve E L' (ucons_ty UL ty ty')
      (λ x π, (∀ y, phd x.2 = Some y → Φ y π) ∧ Φ' (x.1, ptl x.2) π).
  Proof.
    iIntros (Rslv Rslv' G F [cs [o os]] d g tid Ti Ma) "#LFT #LCNT #PROPH #UNIQ #TIME #E #L G [T1 T2]".
    destruct o as [y|]; rewrite /=.
    - iMod (fractional.frac_split_guard_in_half NllftG with "G L") as (hγ) "[F1 [F2 [#Ghalf #back]]]".
      { solve_ndisj. }
      iMod (Rslv with "LFT LCNT PROPH UNIQ TIME E Ghalf F1 T1") as "ToObs"; [done|].
      iMod (Rslv' with "LFT LCNT PROPH UNIQ TIME E Ghalf F2 T2") as "ToObs'"; [done|].
      iCombine "ToObs ToObs'" as "ToObs".
      iModIntro. iApply (step_fupdN_wand with "ToObs"). iIntros "[A B]".
      iMod "A". iMod "B". iDestruct "A" as "[A F1]". iDestruct "B" as "[B F2]".
      iDestruct ("back" with "F1 F2") as "G".
      iMod (fupd_mask_mono with "G") as "G". { solve_ndisj. }
      iFrame "G". iCombine "A B" as "C".
      iModIntro. iApply proph_obs_impl; [|done]=> π /= [??]. split; [|done]. by intros ? [= <-].
    - iMod (Rslv' with "LFT LCNT PROPH UNIQ TIME E L G T2") as "ToObs"; [done|].
      iModIntro. iApply (step_fupdN_wand with "ToObs"). iIntros ">[Obs $]".
      iModIntro. iApply proph_obs_impl; [|done]=> π /= ?. by split.
  Qed.

  Lemma union_resolve {𝔄l} UL (tyl: typel 𝔄l) Φl E L' :
    resolvel E L' tyl Φl →
    resolve E L' (union_ty UL tyl) (λ x π, ∀ i y, x.2 -!! i = Some y → (Φl -!! i) y π).
  Proof.
    elim.
    - eapply resolve_impl; [apply resolve_just|]=> x π _ i. inv_fin i.
    - intros ?? ty ? tyl' ? Hr _ IH. eapply resolve_impl; [by apply ucons_resolve|].
      intros [cs [o os]] π [H1 H2] i. inv_fin i; [intros z Hz; by apply H1|].
      intros j z Hz. by apply (H2 j z).
  Qed.

  Global Instance ucons_res_own {𝔄 𝔄l} UL (ty: type 𝔄) (ty': type (unionₛ UL 𝔄l)) :
    ResOwn ty → ResOwn ty' → ResOwn (ucons_ty UL ty ty').
  Proof.
    intros R1 R2 [cs [o os]] d g tid. rewrite /= (R2 (cs, os)). f_equiv; [|done].
    destruct o; [apply R1|done].
  Qed.

  Global Instance unil_res_own UL : ResOwn (unil_ty UL).
  Proof. done. Qed.

  Global Instance union_res_own {𝔄l} UL (tyl: typel 𝔄l) :
    TCHForall (λ 𝔄, @ResOwn _ _ 𝔄) tyl → ResOwn (union_ty UL tyl).
  Proof. elim; apply _. Qed.
End union_resolve.

(** ** Subtyping, field-wise ([design_docs/unions.md], §4)

The map [union_mapₛ UL fl] keeps the chunks and maps each [Some] entry by the map of its
field. It preserves the bytes ([syn_bincl_union_map]) when the fields have the same
MiniRust types (so the effective layouts agree) and the maps of the fields preserve the
bytes. Each [Some] entry of a represented union is represented at its field
([union_frepr_field]); the map of the field gives a representation of its image at the same
bytes, with the same cells ([syn_cells_pres]), so the image has the same cell entries, at the
same indices, and its cell-free entries decode from the same erased chunks
([union_fval_frepr_map]). *)

(** The cells of a represented fancy value are its groups. *)
Lemma frepr_mcells_ids R m fbs fv :
  frepr R m fbs fv → (λ c : nat * positive * mty, c.1.2) <$> mcells m fv = fv_cells fv.
Proof.
  have Hcat : ∀ (ll : list (list (nat * positive * mty))),
    (λ c : nat * positive * mty, c.1.2) <$> concat ll = concat ((λ l : list (nat * positive * mty), (λ c : nat * positive * mty, c.1.2) <$> l) <$> ll).
  { induction ll as [|l ll IH]; [done|]. by rewrite /= fmap_app IH. }
  have Hsh : ∀ o cl, (λ c : nat * positive * mty, c.1.2) <$> mshift o cl = (λ c : nat * positive * mty, c.1.2) <$> cl.
  { intros o cl. rewrite /mshift -list_fmap_compose. by apply list_fmap_ext. }
  induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
    |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrd
    |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad].
  - done.
  - by rewrite mcells_lift fv_cells_lift.
  - rewrite mcells_tuple Hcat /= map_list_fmap. f_equal.
    apply list_eq=> k. rewrite list_lookup_fmap list_lookup_imap list_lookup_fmap.
    destruct (fvs !! k) as [fvk|] eqn:Hk; [|done]. simpl. f_equal.
    destruct (lookup_lt_is_Some_2 fs k) as [[o fm] Hf].
    { rewrite -Hlenf. by eapply lookup_lt_Some. }
    rewrite Hf Hsh. exact (IH k (o, fm) fvk Hf Hk).
  - by rewrite mcells_enum Hvm Hsh.
  - rewrite mcells_union Hcat /= map_list_fmap -list_fmap_compose. f_equal.
    apply list_eq=> k. rewrite !list_lookup_fmap.
    destruct (ces !! k) as [e|] eqn:Hk; [|done]. simpl. f_equal.
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hk) as ([o fm] & Hf & Hef). rewrite Hef Hsh.
    exact (IH k e (o, fm) Hk Hf).
Qed.

(** The entries of a union value, by their fancy values. *)
Definition uentries {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : list (option (option FValue)) :=
  plist_to_list (pmap (λ _ o, match o with Some y => Some (syn_fval y) | None => None end) x.2).

(** [uent_rel m oa ob]: the entry [ob] at a field of MiniRust type [m] is [Some] iff [oa] is,
    and represents the bytes that represent [oa], with the same cells. *)
Definition uent_rel (m : mty) (oa ob : option (option FValue)) : Prop :=
  (oa = None ↔ ob = None) ∧
  ∀ R fbs fva, oa = Some (Some fva) → length fbs = mty_size m → frepr R m fbs fva →
    ∃ fvb, ob = Some (Some fvb) ∧ frepr R m fbs fvb ∧ mcells m fva = mcells m fvb.

(** The shape of an entry: absent, without a fancy value, with or without cells. *)
Definition ushape (oe : option (option FValue)) : option (option bool) :=
  option_map (option_map (λ fv, bool_decide (fv_cells fv = []))) oe.

Lemma ucell_go_shape j ovs ovs' ces :
  ushape <$> ovs = ushape <$> ovs' → ucell_go j ovs = Some ces →
  ∃ ces', ucell_go j ovs' = Some ces' ∧ ces'.*1 = ces.*1.
Proof.
  induction ovs as [|oe ovs IH] in j, ovs', ces |- *; destruct ovs' as [|oe' ovs']; try done.
  - intros _ [= <-]. by exists [].
  - intros [= Hs Hss]. destruct oe as [[fv|]|], oe' as [[fv'|]|]; simplify_eq/=; try done.
    + destruct (decide (fv_cells fv = [])) as [Hc|Hc], (decide (fv_cells fv' = [])) as [Hc'|Hc'];
        rewrite ?(bool_decide_eq_true_2 _ Hc) ?(bool_decide_eq_false_2 _ Hc)
          ?(bool_decide_eq_true_2 _ Hc') ?(bool_decide_eq_false_2 _ Hc') in Hs; try done;
        [by apply IH|].
      intros (ces0 & Hc0 & ->)%fmap_Some_1. destruct (IH _ _ _ Hss Hc0) as (ces1 & -> & Hf).
      exists ((j, fv') :: ces1). split; [done|]. by rewrite !fmap_cons Hf.
    + by apply IH.
Qed.

Lemma omap_fst_eq {B} (zs : list B) (l l' : list (nat * FValue)) :
  l.*1 = l'.*1 → omap (λ e, zs !! e.1) l = omap (λ e, zs !! e.1) l'.
Proof.
  induction l as [|e l IH] in l' |- *; destruct l' as [|e' l']; try done.
  intros [= He Hl]. specialize (IH l' Hl). cbn [omap list_omap]. rewrite He IH. done.
Qed.

Lemma syn_fval_union {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) :
  syn_fval x = union_fval UL (syn_mty <$> 𝔄l) x.1 (uentries x).
Proof. done. Qed.

Lemma length_uentries {UL 𝔄l} (x: ~~(unionₛ UL 𝔄l)) : length (uentries x) = length 𝔄l.
Proof. apply length_plist_to_list. Qed.

(** The erased chunks of fancy bytes decode at a field as the erased bytes do. *)
Lemma union_fchunks_decode UL 𝔄l fbs j f :
  length fbs = union_size UL 𝔄l →
  zip (union_lay UL (syn_mty <$> 𝔄l)).(ul_offsets) (syn_mty <$> 𝔄l) !! j = Some f →
  decode_value f.2 (list_slice f.1 (mty_size f.2) (fb_erase <$> fbs)) =
  decode_value f.2 (list_slice f.1 (mty_size f.2)
    (encode_value (union_mty UL (syn_mty <$> 𝔄l)) (VUnion (map (map fb_erase)
      (fchunks (union_lay UL (syn_mty <$> 𝔄l)).(ul_chunks) fbs))))).
Proof.
  intros Hlen Hf. set L := union_lay UL (syn_mty <$> 𝔄l).
  have HL := union_lay_wf UL _ (syn_mty_wf_list 𝔄l). fold L in HL.
  destruct HL as (HlenL & Hwf & Hcov).
  apply lookup_zip_with_Some in Hf as (o & m & -> & Ho & Hm).
  apply (ul_covered_decode L (syn_mty <$> 𝔄l) j); [done|done|done| |].
  - by rewrite length_fmap length_fill_fields length_replicate Hlen.
  - intros k Hk. rewrite fchunks_erase.
    symmetry. apply (encode_union_chunks (zip L.(ul_offsets) (syn_mty <$> 𝔄l)) _ _ L.(ul_align));
      [done|by rewrite length_fmap|done].
Qed.

(** If the entries [ovs'] are related to those of a represented union value [x] field by
    field ([uent_rel]), then the union with the chunks of [x] and the entries [ovs'] is
    represented by the same bytes, with the same cells. *)
Lemma union_fval_frepr_map R UL 𝔄l (x: ~~(unionₛ UL 𝔄l)) ovs' fbs fv :
  length ovs' = length 𝔄l →
  (∀ j m oa ob, (syn_mty <$> 𝔄l) !! j = Some m → uentries x !! j = Some oa → ovs' !! j = Some ob →
     uent_rel m oa ob) →
  syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv →
  ∃ fv', union_fval UL (syn_mty <$> 𝔄l) x.1 ovs' = Some fv' ∧
    frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv' ∧
    mcells (syn_mty (unionₛ UL 𝔄l)) fv = mcells (syn_mty (unionₛ UL 𝔄l)) fv'.
Proof.
  intros Hlen' Hrel Hx Hr.
  set L := union_lay UL (syn_mty <$> 𝔄l).
  have HlenL : length L.(ul_offsets) = length 𝔄l.
  { rewrite length_union_lay; [by rewrite length_fmap|apply syn_mty_wf_list]. }
  destruct (union_frepr_chunks _ _ _ _ _ _ Hx Hr) as (_ & Hlen & _).
  (* Each [Some] entry of [x] is represented at its field, and so is its image. *)
  have Hent : ∀ j f fva, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! j = Some f →
      uentries x !! j = Some (Some (Some fva)) →
      ∃ fvb, ovs' !! j = Some (Some (Some fvb)) ∧
        frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fva ∧
        frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) fvb ∧ mcells f.2 fva = mcells f.2 fvb.
  { intros j f fva Hf Hov.
    destruct (plist_to_list_pmap_opt_Some (λ X (y : ~~X), syn_fval y) _ _ _ Hov)
      as (i & -> & y & Hy & Hfy).
    rewrite union_fields_lookup in Hf. injection Hf as <-.
    destruct (union_frepr_field R UL 𝔄l x fv fbs i y Hx Hr Hy) as (fvy & Hfvy & Hry & _).
    rewrite Hfvy in Hfy. injection Hfy as ->.
    destruct (lookup_lt_is_Some_2 ovs' i) as [ob Hob]; [rewrite Hlen'; apply fin_to_nat_lt|].
    have Hm : (syn_mty <$> 𝔄l) !! fin_to_nat i = Some (syn_mty (𝔄l !!ₗ i)).
    { by rewrite list_lookup_fmap llookup_lookup. }
    destruct (Hrel _ _ _ _ Hm Hov Hob) as [_ Hr'].
    have Hl : length (list_slice (union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)) fbs) =
      mty_size (syn_mty (𝔄l !!ₗ i)).
    { have := union_offset_bound UL 𝔄l i. rewrite /list_slice length_take length_drop Hlen /syn_bsize.
      lia. }
    destruct (Hr' R _ fva eq_refl Hl Hry) as (fvb & -> & Hrb & Hmc). by exists fvb. }
  destruct x as [cs os]. rewrite syn_fval_union in Hx. cbn [fst] in Hx |- *.
  set ovs := uentries (cs, os) in Hx Hrel Hent.
  have Hlen0 : length ovs = length 𝔄l by apply length_uentries.
  apply union_fval_spec in Hx as (ces & -> & Hces & Hok).
  have Hr0 := Hr. rewrite syn_mty_union in Hr0.
  destruct (frepr_union_inv _ _ _ _ _ _ _ _ Hr0)
    as (Hfc & _ & ufs & Hnd & Hufs & Hdisj & Hce & Hfs & Hpad).
  destruct (ucell_entries_spec _ _ Hces) as (H1 & H2 & H3 & H4).
  destruct (union_fok_spec _ _ _ _ _ Hok) as (_ & HentX & _ & _ & _).
  rewrite (omap_Forall2 _ _ _ Hufs) in HentX.
  have Hzip : ∀ j, (j < length 𝔄l)%nat → ∃ f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! j = Some f.
  { intros j Hj. apply lookup_lt_is_Some_2. rewrite length_zip_with HlenL length_fmap. lia. }
  (* The entries have the same shapes. *)
  have Hshape : ushape <$> ovs = ushape <$> ovs'.
  { apply list_eq=> j. rewrite !list_lookup_fmap.
    destruct (ovs !! j) as [oa|] eqn:Ha, (ovs' !! j) as [ob|] eqn:Hb; simpl.
    - f_equal. have Hj : (j < length 𝔄l)%nat by rewrite -Hlen0; eapply lookup_lt_Some.
      destruct (Hzip j Hj) as [f Hf].
      have Hm : (syn_mty <$> 𝔄l) !! j = Some f.2.
      { apply lookup_zip_with_Some in Hf as (? & ? & -> & _ & ?). done. }
      destruct (Hrel _ _ _ _ Hm Ha Hb) as [Hn _].
      destruct oa as [[fva|]|].
      + destruct (Hent j f fva Hf Ha) as (fvb & Hb' & Hra & Hrb & Hmc).
        rewrite Hb in Hb'. injection Hb' as ->. simpl. do 2 f_equal. apply bool_decide_ext.
        rewrite -(frepr_mcells_ids _ _ _ _ Hra) -(frepr_mcells_ids _ _ _ _ Hrb) Hmc. done.
      + by destruct (H3 _ _ Ha).
      + by rewrite (proj1 Hn eq_refl).
    - apply lookup_lt_Some in Ha. apply lookup_ge_None in Hb. lia.
    - apply lookup_ge_None in Ha. apply lookup_lt_Some in Hb. lia.
    - done. }
  destruct (ucell_go_shape 0 _ _ _ Hshape Hces) as (ces' & Hces' & Hfst).
  destruct (ucell_entries_spec _ _ Hces') as (H1' & H2' & H3' & H4').
  have Hlenc : length ces' = length ces.
  { by rewrite -(length_fmap fst ces') Hfst length_fmap. }
  have Hufs' : Forall2 (λ e f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f) ces' ufs.
  { have H := proj2 (Forall2_fmap_l fst
      (λ k f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! k = Some f) ces ufs) Hufs.
    rewrite -Hfst in H. by apply Forall2_fmap_l in H. }
  (* The cell entries at the same position are at the same field, with the same cells. *)
  have Hpair : ∀ k e e', ces !! k = Some e → ces' !! k = Some e' →
      e.1 = e'.1 ∧ ∃ f, zip L.(ul_offsets) (syn_mty <$> 𝔄l) !! e.1 = Some f ∧
        frepr R f.2 (list_slice f.1 (mty_size f.2) fbs) e'.2 ∧ mcells f.2 e.2 = mcells f.2 e'.2.
  { intros k e e' Hk Hk'.
    have He1 : e.1 = e'.1.
    { have := list_lookup_fmap fst ces k. rewrite Hk -Hfst list_lookup_fmap Hk' /=.
      by intros [= ->]. }
    split; [done|].
    destruct (H1 k e Hk) as (Hov & _). destruct (H1' k e' Hk') as (Hov' & _).
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hk) as (f & _ & Hef).
    destruct (Hent _ _ _ Hef Hov) as (fvb & Hb & _ & Hrb & Hmc).
    rewrite He1 Hov' in Hb. injection Hb as <-. eauto. }
  have Hok' : union_fok UL (syn_mty <$> 𝔄l) cs ovs' ces'.
  { move: Hok. rewrite /union_fok. cbv zeta. rewrite (omap_fst_eq _ ces' ces Hfst).
    rewrite !andb_True. intros [[[Hsh _] Hlab] Hd]. split_and!; try done.
    apply forallb_True, Forall_lookup=> j [f oe] Hj.
    apply lookup_zip_with_Some in Hj as (f' & oe' & [= <- <-] & Hf & Hoe). cbn [fst snd].
    rewrite (omap_Forall2 _ _ _ Hufs).
    destruct oe as [[fvb|]|]; [|by destruct (H3' _ _ Hoe)|done].
    rewrite /uentry_okb. destruct (decide (fv_cells fvb = [])) as [Hc|Hc]; last first.
    { apply orb_True; left. by apply bool_decide_pack. }
    apply orb_True; right.
    have Hj : (j < length 𝔄l)%nat by rewrite -Hlen'; eapply lookup_lt_Some.
    destruct (lookup_lt_is_Some_2 ovs j) as [oa Ha]; [lia|].
    have Hs : (ushape <$> ovs) !! j = (ushape <$> ovs') !! j by rewrite Hshape. rewrite !list_lookup_fmap Ha Hoe in Hs.
    destruct oa as [[fva|]|]; simpl in Hs; try discriminate Hs. injection Hs as Hs.
    have Hca : fv_cells fva = [].
    { rewrite (bool_decide_eq_true_2 _ Hc) in Hs. by apply bool_decide_eq_true_1 in Hs. }
    destruct (HentX _ _ _ Hf Ha Hca) as (va & -> & _ & Hap).
    destruct (Hent _ _ _ Hf Ha) as (fvb' & Hb' & _ & Hrb & _). rewrite Hoe in Hb'.
    injection Hb' as <-.
    destruct (fv_nocells_lift _ _ _ _ Hrb Hc) as [vb ->].
    destruct (frepr_lift _ _ _ _ Hrb) as (bs & Hbs & Hdb).
    rewrite fv_unlift_lift /ufield_okb. apply andb_True. split; [|by apply bool_decide_pack].
    apply bool_decide_pack. rewrite Hfc -(union_fchunks_decode UL 𝔄l fbs j f Hlen Hf).
    by rewrite /list_slice -fmap_drop -fmap_take -/(list_slice _ _ fbs) Hbs fb_erase_plain. }
  have Hlt : ∀ k e', ces' !! k = Some e' → ∃ e, ces !! k = Some e.
  { intros k e' Hk. apply lookup_lt_is_Some_2. rewrite -Hlenc. by eapply lookup_lt_Some. }
  exists (FVUnion cs ces'). split_and!.
  - rewrite /union_fval /ucell_entries Hces' /= (Is_true_true_1 _ Hok'). done.
  - rewrite syn_mty_union Hfc. apply (frepr_union _ _ _ _ _ _ _ ufs); try done.
    + intros k e f Hk Hf. split; [by destruct (H1' k e Hk)|].
      destruct (Hlt k e Hk) as [e0 He0]. by destruct (Hce k e0 f He0 Hf).
    + intros k e f Hk Hf. destruct (Hlt k e Hk) as [e0 He0].
      destruct (Hpair k e0 e He0 Hk) as (_ & f' & Hf' & Hrb & _).
      have := Forall2_lookup_lr _ _ _ _ _ _ Hufs He0 Hf. rewrite Hf'. by intros [= ->].
  - rewrite syn_mty_union !mcells_union. f_equal. apply list_eq=> k. rewrite !list_lookup_fmap.
    destruct (ces !! k) as [e|] eqn:Hk, (ces' !! k) as [e'|] eqn:Hk'; simpl.
    + destruct (Hpair k e e' Hk Hk') as (He1 & [o fm] & Hf & _ & Hmc). by rewrite -He1 Hf Hmc.
    + apply lookup_lt_Some in Hk. apply lookup_ge_None in Hk'. lia.
    + apply lookup_ge_None in Hk. apply lookup_lt_Some in Hk'. lia.
    + done.
Qed.

(** The entries of a union value and of its image by [union_mapₛ] are related both ways. *)
Lemma uentries_map_rel {𝔄l 𝔅l} UL (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) (x: ~~(unionₛ UL 𝔄l)) :
  syn_mty <$> 𝔄l = syn_mty <$> 𝔅l → (∀ i, syn_bincl (fl -2!! i)) →
  ∀ j m oa ob, (syn_mty <$> 𝔄l) !! j = Some m → uentries x !! j = Some oa →
    uentries (union_mapₛ UL fl ~~$ₛ x) !! j = Some ob → uent_rel m oa ob ∧ uent_rel m ob oa.
Proof.
  destruct x as [cs os]. rewrite /uentries /=. clear cs.
  induction 𝔄l as [|𝔄 𝔄l IH] in 𝔅l, fl, os |- *; destruct 𝔅l as [|𝔅 𝔅l]; try by destruct fl.
  destruct fl as [f fl], os as [o os]. intros [= Hm0 Hm] Hb [|j] m oa ob; simpl.
  - intros [= <-] [= <-] [= <-]. have Hf := Hb 0%fin. simpl in Hf.
    destruct Hf as (_ & Hfb & Hcp & _).
    destruct o as [a|]; simpl; [|split; split; done || (by intros ??? [=])].
    split; split; [done| |done|].
    + intros R fbs fva [= Ha] Hl Hr.
      destruct (proj1 (Hfb a R fbs)) as [_ (fvb & Hfvb & Hrb)]; [split; [done|eauto]|].
      exists fvb. split; [by rewrite Hfvb|]. rewrite -Hm0 in Hrb. split; [done|].
      rewrite {2}Hm0. apply (Hcp a R fbs); [split; [done|eauto]|done..].
    + intros R fbs fvb [= Hfvb] Hl Hr.
      have Hb' : syn_fbytes R (f ~~$ₛ a) fbs.
      { split; [by rewrite /syn_bsize -Hm0|]. exists fvb. by rewrite -Hm0. }
      destruct (proj2 (Hfb a R fbs) Hb') as [Hl' (fva & Hfva & Hra)].
      exists fva. split; [by rewrite Hfva|]. split; [done|]. symmetry.
      rewrite {2}Hm0. apply (Hcp a R fbs); [split; [done|eauto]|done..].
  - intros Hj Ha Hb'. exact (IH 𝔅l fl os Hm (λ i, Hb (FS i)) j m oa ob Hj Ha Hb').
Qed.

Lemma syn_bincl_union_map {𝔄l 𝔅l} UL (fl: plist2 (λ 𝔄 𝔅, 𝔄 →ₛ 𝔅) 𝔄l 𝔅l) :
  syn_mty <$> 𝔄l = syn_mty <$> 𝔅l → (∀ i, syn_bincl (fl -2!! i)) →
  syn_bincl (union_mapₛ UL fl).
Proof.
  intros Hm Hb.
  have Hsm : syn_mty (unionₛ UL 𝔄l) = syn_mty (unionₛ UL 𝔅l) by rewrite !syn_mty_union Hm.
  have Hlen : length 𝔅l = length 𝔄l.
  { by rewrite -(length_fmap syn_mty 𝔄l) Hm length_fmap. }
  have Hrel := uentries_map_rel UL fl.
  (* The image of a represented value is represented, with the same cells, and conversely. *)
  have Key : ∀ x R fbs fv, syn_fval x = Some fv → frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv →
      ∃ fv', syn_fval (union_mapₛ UL fl ~~$ₛ x) = Some fv' ∧
        frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv' ∧
        mcells (syn_mty (unionₛ UL 𝔄l)) fv = mcells (syn_mty (unionₛ UL 𝔄l)) fv'.
  { intros x R fbs fv Hx Hr.
    destruct (union_fval_frepr_map R UL 𝔄l x (uentries (union_mapₛ UL fl ~~$ₛ x)) fbs fv)
      as (fv' & Hfv' & Hr' & Hmc); [by rewrite length_uentries| |done|done|].
    { intros j m oa ob ???. by apply (Hrel x Hm Hb j m oa ob). }
    exists fv'. by rewrite syn_fval_union -Hm. }
  have Key' : ∀ x R fbs fv', syn_fval (union_mapₛ UL fl ~~$ₛ x) = Some fv' →
      frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv' →
      ∃ fv, syn_fval x = Some fv ∧ frepr R (syn_mty (unionₛ UL 𝔄l)) fbs fv.
  { intros x R fbs fv' Hx Hr. rewrite Hsm in Hr.
    destruct (union_fval_frepr_map R UL 𝔅l (union_mapₛ UL fl ~~$ₛ x) (uentries x) fbs fv')
      as (fv & Hfv & Hr' & _); [by rewrite length_uentries| |done|done|].
    { intros j m ob oa Hj ??. rewrite -Hm in Hj. by apply (Hrel x Hm Hb j m oa ob). }
    exists fv. rewrite Hsm. by rewrite syn_fval_union Hm. }
  split; [by rewrite /syn_bsize Hsm|]. split; [|split; [|split]].
  - intros x R fbs. rewrite /syn_fbytes /syn_bsize -Hsm. split.
    + intros [Hl (fv & Hx & Hr)]. split; [done|].
      destruct (Key x R fbs fv Hx Hr) as (fv' & ? & ? & _). eauto.
    + intros [Hl (fv' & Hx & Hr)]. split; [done|]. by apply (Key' x R fbs fv').
  - intros x R fbs fv fv' (_ & fv0 & Hx0 & Hr) Hx Hx'. rewrite Hx in Hx0. injection Hx0 as <-.
    destruct (Key x R fbs fv Hx Hr) as (fv'' & Hx'' & _ & Hmc).
    rewrite Hx' in Hx''. injection Hx'' as <-. by rewrite -Hsm.
  - by rewrite /syn_align Hsm.
  - change (syn_pbytes (unionₛ UL 𝔄l)) with (PBAny (mty_size (syn_mty (unionₛ UL 𝔄l)))).
    change (syn_pbytes (unionₛ UL 𝔅l)) with (PBAny (mty_size (syn_mty (unionₛ UL 𝔅l)))).
    rewrite Hsm. by intros ??.
Qed.

Section union_subtype.
  Context `{!typeG Σ}.

  Local Lemma union_gho_incl {𝔄l 𝔅l} UL E L (tyl: typel 𝔄l) (tyl': typel 𝔅l) fl :
    subtypel E L tyl tyl' fl →
    llctx_interp L -∗ □ (elctx_interp E -∗
      (ty_lft (union_ty UL tyl') ⊑ ty_lft (union_ty UL tyl)) ∗
      (□ ∀x d g tid, (union_ty UL tyl).(ty_gho_own) x d g tid -∗
         (union_ty UL tyl').(ty_gho_own) (union_mapₛ UL fl ~~$ₛ x) d g tid ∗
         ((union_ty UL tyl').(ty_gho_own) (union_mapₛ UL fl ~~$ₛ x) d g tid -∗
           (union_ty UL tyl).(ty_gho_own) x d g tid)) ∗
      (□ ∀x d g tid, (union_ty UL tyl).(ty_gho_pers) x d g tid -∗
         (union_ty UL tyl').(ty_gho_pers) (union_mapₛ UL fl ~~$ₛ x) d g tid) ∗
      (□ ∀κ x d g tid, (union_ty UL tyl).(ty_shr) κ x d g tid -∗
         (union_ty UL tyl').(ty_shr) κ (union_mapₛ UL fl ~~$ₛ x) d g tid)).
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
      + iIntros "!>" ([cs [o os]] d g tid) "[A B] /=".
        iDestruct ("InOwn'" $! (cs, os) with "B") as "[B1 B2]".
        destruct o as [y|]; simpl.
        * iDestruct ("InOwn" with "A") as "[A1 A2]". iFrame "A1 B1". iIntros "[A3 B3]".
          iDestruct ("A2" with "A3") as "$". iApply ("B2" with "B3").
        * iFrame "B1". iIntros "[_ B3]". iSplit; [done|]. iApply ("B2" with "B3").
      + iIntros "!>" ([cs [o os]] d g tid) "[A B] /=".
        iSplitL "A"; [|by iApply ("InOwnPers'" $! (cs, os))].
        destruct o as [y|]; [|done]. by iApply "InOwnPers".
      + iIntros "!>" (κ [cs [o os]] d g tid) "[A B] /=".
        iSplitL "A"; [|by iApply ("InShr'" $! κ (cs, os))].
        destruct o as [y|]; [|done]. by iApply "InShr".
  Qed.

  (** Covariant field-wise subtyping: the fields have the same MiniRust types (so the
      union has the same layout), and the chunks are unchanged. *)
  Lemma union_subtype {𝔄l 𝔅l} E L UL (tyl: typel 𝔄l)
      (tyl': typel 𝔅l) fl :
    syn_mty <$> 𝔄l = syn_mty <$> 𝔅l → subtypel E L tyl tyl' fl →
    subtype E L (union_ty UL tyl) (union_ty UL tyl') (union_mapₛ UL fl).
  Proof.
    move=> Hm Subs. iIntros "L".
    iDestruct (union_gho_incl UL E L with "L") as "#Gho"; [done|].
    iDestruct (subtypel_llctx_lookup with "L") as "#InTyl"; [done|].
    iIntros "!> #E".
    iAssert ⌜∀ i, syn_bincl (fl -2!! i)⌝%I as %Hb.
    { iSpecialize ("InTyl" with "E"). rewrite bi.pure_forall. iIntros (i).
      by iDestruct ("InTyl" $! i) as "[$ _]". }
    iSplit; [iPureIntro; by apply syn_bincl_union_map|].
    iDestruct ("Gho" with "E") as "($ & #$ & #$ & #$)".
  Qed.

  Lemma union_eqtype {𝔄l 𝔅l} E L UL (tyl: typel 𝔄l)
      (tyl': typel 𝔅l) fl gl :
    syn_mty <$> 𝔄l = syn_mty <$> 𝔅l → eqtypel E L tyl tyl' fl gl →
    eqtype E L (union_ty UL tyl) (union_ty UL tyl') (union_mapₛ UL fl) (union_mapₛ UL gl).
  Proof. move=> Hm /eqtypel_subtypel[??]. by split; apply union_subtype. Qed.
End union_subtype.

(** The side condition on the MiniRust types of the fields is closed by computation. *)
Global Hint Extern 100 (@eq (list mty) _ _) => reflexivity : lrust_typing.
Global Hint Resolve union_subtype union_eqtype : lrust_typing.
