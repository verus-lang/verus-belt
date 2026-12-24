From iris.proofmode Require Import tactics.
From lrust.util Require Import basic.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export base.
From lrust.typing Require Export lifetime lft_count.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Definition elctx_elt : Type := lft * lft.
Notation elctx := (list elctx_elt).

Declare Scope lrust_elctx_scope.
Delimit Scope lrust_elctx_scope with EL.
(* We need to define [elctx] and [llctx] as notations to make eauto
   work. But then, Coq is not able to bind them to their
   notations, so we have to use [Arguments] everywhere. *)
Bind Scope lrust_elctx_scope with elctx_elt.

Notation "κ1 ⊑ₑ κ2" := (@pair lft lft κ1 κ2) (at level 55).

(** An element of the local lifetime context: the lifetime, its parents and its count of
    outstanding open tokens (see [lft_count.v]). *)
Definition llctx_elt : Type := lkey * nat.
Notation llctx := (list llctx_elt).

Notation "κ ⊑ₗ{ n } κl" := (@pair lkey nat (@pair lft (list lft) κ κl) n)
  (at level 55, format "κ  ⊑ₗ{ n }  κl").
Notation "κ ⊑ₗ κl" := (@pair lkey nat (@pair lft (list lft) κ κl) 0%nat) (at level 55).

(* External lifetime context. *)
Definition elctx_elt_interp `{!invGS Σ, !llft_logicGS Σ} (x : elctx_elt) : iProp Σ :=
  (x.1 ⊑ x.2)%I.
Notation elctx_interp := (big_sepL (λ _, elctx_elt_interp)).




Section lft_contexts.
  Context `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ}.
  Implicit Type (κ: lft).

  Global Instance elctx_interp_permut :
    Proper ((≡ₚ) ==> (⊣⊢)) elctx_interp.
  Proof. intros ???. by apply big_opL_permutation. Qed.
  Global Instance elctx_interp_persistent E :
    Persistent (elctx_interp E).
  Proof. apply _. Qed.
  Lemma elctx_interp_app (E1 E2 : elctx) :
    elctx_interp (E1 ++ E2) ⊣⊢ elctx_interp E1 ∗ elctx_interp E2.
  Proof. apply big_sepL_app. Qed.

  (** Local lifetime context. One unit [n] of the count of an element is two open tokens:
      every open of a place is held twice, by the opened node and by the outermost
      enclosing unique borrow node (see [lctx_lft_alive_count]). *)
  Definition llctx_elt_interp (x : llctx_elt) : iProp Σ :=
    ⌜∃ κ0, x.1.1 = lft_intersect_list x.1.2 ⊓ κ0⌝ ∗ open_count x.1 (2 * x.2).

  Global Instance llctx_elt_interp_timeless (x: llctx_elt) : Timeless (llctx_elt_interp x).
  Proof. apply _. Qed.

  Definition llctx_interp (L : llctx) : iProp Σ :=
    ([∗ list] x ∈ L, llctx_elt_interp x)%I.

  Global Instance llctx_interp_timeless (L: llctx) : Timeless (llctx_interp L).
  Proof. apply _. Qed.

  Global Instance llctx_interp_permut :
    Proper ((≡ₚ) ==> (⊣⊢)) llctx_interp.
  Proof. intros x y Hequiv. apply big_opL_permutation. trivial. Qed.

  (** Beginning and ending an element (at count 0). *)
  Lemma llctx_elt_new E κl : ↑Nllft ∪ ↑NllftC ⊆ E →
    llft_ctx -∗ lcnt_ctx ={E}=∗ ∃ Λ, ⌜Λ ≠ ∅⌝ ∗ llctx_elt_interp (lft_intersect_list κl ⊓ Λ ⊑ₗ κl).
  Proof.
    iIntros (?) "#LFT #LCNT".
    iMod (llftl_begin' with "LFT") as (Λ) "[Λ %]"; [set_solver|].
    iMod (open_count_deposit (lft_intersect_list κl ⊓ Λ, κl) with "LCNT [Λ]") as "C"; [set_solver| |].
    { iExists Λ. by iFrame "Λ". }
    iModIntro. iExists Λ. iFrame "C". iPureIntro. split; [done|by eexists].
  Qed.

  Lemma llctx_elt_end E κ κl : ↑NllftC ⊆ E →
    lcnt_ctx -∗ llctx_elt_interp (κ ⊑ₗ κl) ={E}=∗
      ∃ κ0, ⌜κ = lft_intersect_list κl ⊓ κ0 ∧ κ0 ≠ ∅⌝ ∗ @[κ0].
  Proof.
    iIntros (?) "#LCNT [_ C]". iMod (open_count_withdraw with "LCNT C") as ">R"; [done|].
    iDestruct "R" as (κ0) "(% & ? & %)". iModIntro. iExists κ0. by iFrame.
  Qed.

  Lemma llctx_interp_make_guarded `{fractional.frac_logicG Σ} (L : llctx) (E: coPset) :
    (↑NllftG ⊆ E) →
    llctx_interp L ⊢ |={E}=> ∃ (γ: gname) ,
        fractional.half γ ∗ fractional.half γ ∗ (fractional.half γ &&{↑NllftG}&&> llctx_interp L)
          ∗ □ (fractional.half γ -∗ fractional.half γ ={↑NllftG}=∗ llctx_interp L).
  Proof.
    iIntros (?) "L". iApply (fractional.frac_split_guard_in_half with "L"); trivial.
    iApply guards_refl.
  Qed.

  (** The same, with the guard of the half token at a lifetime [κ] whose token [L] guards
      (e.g. from [lctx_lft_alive]). *)
  Lemma llctx_interp_make_guarded_lft `{fractional.frac_logicG Σ} (L : llctx) κ (E: coPset) :
    (↑NllftG ⊆ E) →
    (llctx_interp L &&{↑NllftG}&&> @[κ]) -∗ llctx_interp L ={E}=∗ ∃ (γ: gname),
      fractional.half γ ∗ fractional.half γ ∗ (fractional.half γ &&{↑NllftG}&&> llctx_interp L) ∗
      (fractional.half γ &&{↑NllftG}&&> @[κ]) ∗
      □ (fractional.half γ -∗ fractional.half γ ={↑NllftG}=∗ llctx_interp L).
  Proof.
    iIntros (?) "#Alv L". iMod (llctx_interp_make_guarded with "L") as (γ) "(H1 & H2 & #G & #B)"; [done|].
    iModIntro. iExists γ. iFrame "H1 H2 G B". by iApply (guards_transitive with "G Alv").
  Qed.

  Context (E : elctx) (L : llctx).

  (* Lifetime inclusion *)
  Definition lctx_lft_incl κ κ' : Prop :=
    llctx_interp L -∗ □ (elctx_interp E -∗ κ ⊑ κ').

  Definition lctx_lft_eq κ κ' : Prop :=
    lctx_lft_incl κ κ' ∧ lctx_lft_incl κ' κ.

  Lemma lctx_lft_incl_incl κ κ' : lctx_lft_incl κ κ' → lctx_lft_incl κ κ'.
  Proof. done. Qed.

  Lemma lctx_lft_incl_refl κ : lctx_lft_incl κ κ.
  Proof. iIntros "A". iModIntro. iIntros "B". iApply guards_refl. Qed.

  Global Instance lctx_lft_incl_preorder : PreOrder lctx_lft_incl.
  Proof.
    split; first by intros ?; apply lctx_lft_incl_refl.
    - iIntros (??? H1 H2) "HL".
    iDestruct (H1 with "HL") as "#H1".
    iDestruct (H2 with "HL") as "#H2".
    iClear "∗". iIntros "!> #HE". iApply guards_transitive.
    { by iApply "H1". } by iApply "H2".
  Qed.

  Global Instance lctx_lft_incl_proper :
    Proper (lctx_lft_eq ==> lctx_lft_eq ==> iff) lctx_lft_incl.
  Proof. intros ??[] ??[]. split; intros; by etrans; [|etrans]. Qed.

  Global Instance lctx_lft_eq_equivalence : Equivalence lctx_lft_eq.
  Proof.
    split.
    - by split.
    - intros ?? Heq; split; apply Heq.
    - intros ??? H1 H2. split; etrans; (apply H1 || apply H2).
  Qed.
  
  Lemma lctx_lft_incl_static κ : lctx_lft_incl κ static.
  Proof. iIntros "_ !> _". iApply lft_incl_static. Qed.

  Lemma lctx_lft_incl_local κ κ' κs n :
    κ ⊑ₗ{n} κs ∈ L → κ' ∈ κs → lctx_lft_incl κ κ'.
  Proof.
    iIntros (? Hκ'κs) "H".
    iDestruct (big_sepL_elem_of with "H") as "H"; first done.
    iDestruct "H" as "[%EQ _]". destruct EQ as [κ'' EQ].
    simpl in EQ; subst. iIntros "!> #HE".
    iApply llftl_incl_trans; first by iApply llftl_intersect_incl_l.
    by iApply lft_intersect_list_elem_of_incl.
  Qed.

  Lemma lctx_lft_incl_local' κ κ' κ'' κs n :
    κ ⊑ₗ{n} κs ∈ L → κ' ∈ κs → lctx_lft_incl κ' κ'' → lctx_lft_incl κ κ''.
  Proof. intros. etrans; last done. by eapply lctx_lft_incl_local. Qed.

  Lemma lctx_lft_incl_external κ κ' : κ ⊑ₑ κ' ∈ E → lctx_lft_incl κ κ'.
  Proof.
    iIntros (?) "_!>?". by rewrite /elctx_elt_interp big_sepL_elem_of //.
  Qed.

  Lemma lctx_lft_incl_external' κ κ' κ'' :
    κ ⊑ₑ κ' ∈ E → lctx_lft_incl κ' κ'' → lctx_lft_incl κ κ''.
  Proof. intros. etrans; [|done]. by eapply lctx_lft_incl_external. Qed.

  Lemma lctx_lft_incl_intersect κ κ' κ'' :
    lctx_lft_incl κ κ' → lctx_lft_incl κ κ'' →
    lctx_lft_incl κ (κ' ⊓ κ'').
  Proof.
    iIntros (Hκ' Hκ'') "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!> #HE". iApply llftl_incl_glb. by iApply "Hκ'". by iApply "Hκ''".
  Qed.

  Lemma lctx_lft_incl_intersect_l κ κ' κ'' :
    lctx_lft_incl κ κ' →
    lctx_lft_incl (κ ⊓ κ'') κ'.
  Proof.
    iIntros (Hκ') "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!> #HE". iApply llftl_incl_trans.
      by iApply llftl_intersect_incl_l. by iApply "Hκ'".
  Qed.

  Lemma lctx_lft_incl_intersect_r κ κ' κ'' :
    lctx_lft_incl κ κ' →
    lctx_lft_incl (κ'' ⊓ κ) κ'.
  Proof.
    iIntros (Hκ') "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!> #HE". iApply llftl_incl_trans.
      by iApply llftl_intersect_incl_r. by iApply "Hκ'".
  Qed.

  (** An external inclusion whose left side is an intersection (e.g. [lft_intersect_list κl ⊑ₑ κ],
      added by [type_eternalize]): a lifetime included in both sides is included in its right
      side. *)
  Lemma lctx_lft_incl_external_glb κ κ1 κ2 κ' κ'' :
    κ1 ⊓ κ2 ⊑ₑ κ' ∈ E → lctx_lft_incl κ κ1 → lctx_lft_incl κ κ2 → lctx_lft_incl κ' κ'' →
    lctx_lft_incl κ κ''.
  Proof.
    intros. etrans; [|by eapply lctx_lft_incl_external']. by apply lctx_lft_incl_intersect.
  Qed.

  (* Lifetime aliveness *)

  (** The context guards the aliveness of [κ]. The guard needs the persistent part
      [lcnt_ctx] of the counting protocol (for the elements' deposited tokens). *)
  Definition lctx_lft_alive (κ : lft) : Prop :=
    ⊢ lcnt_ctx -∗ llctx_interp L -∗ elctx_interp E -∗ (llctx_interp L &&{↑NllftG}&&> @[κ]).

  Lemma lctx_lft_alive_static : lctx_lft_alive static.
  Proof. iIntros "**". rewrite -llftl_tok_unit_equiv. iApply guards_true. Qed.

  Lemma lctx_lft_alive_intersect α β :
    lctx_lft_alive α →
    lctx_lft_alive β →
    lctx_lft_alive (α ⊓ β).
  Proof. 
    iIntros (alα alβ) "#LC L E". iDestruct (alα with "LC L E") as "#gα".
    iDestruct (alβ with "LC L E") as "#gβ". 
    iApply guards_and_point; [
      exact: point_prop_llft_alive|by rewrite llftl_tok_inter_and|done..].
  Qed.

  Lemma lctx_lft_alive_tok_list κs :
    Forall lctx_lft_alive κs →
      lctx_lft_alive ( lft_intersect_list κs ).
  Proof.
    elim; [exact: lctx_lft_alive_static|]=>/= ????. 
    by apply lctx_lft_alive_intersect.
  Qed.

  Lemma lctx_lft_alive_local κ κs n:
    κ ⊑ₗ{n} κs ∈ L → Forall lctx_lft_alive κs → lctx_lft_alive κ.
  Proof.
    unfold lctx_lft_alive. intros Hin Hf.
    have H2 := lctx_lft_alive_tok_list _ Hf.
    iIntros "#LC HL #HE".
    iDestruct (H2 with "LC HL HE") as "#Alv".
    iAssert (llctx_interp L &&{↑NllftG}&&> open_count (κ, κs) (2 * n))%I as "#HL1". {
      unfold llctx_interp. leaf_by_sep. iIntros "A".
      destruct (elem_of_list_lookup_1 _ _ Hin) as [i Hso].
      iDestruct (big_sepL_lookup_acc with "A") as "[[P C] J]"; [apply Hso|].
      iFrame "C". iIntros "C". iApply "J". iFrame.
    }
    iDestruct (open_count_guard (κ, κs) (2 * n) with "LC") as "#G".
    iDestruct (guards_transitive with "HL1 G") as "HL2".
    iApply (lcnt_R_guard _ (κ, κs) with "Alv HL2").
  Qed.

  Lemma lctx_lft_alive_incl κ κ':
    lctx_lft_alive κ → lctx_lft_incl κ κ' → lctx_lft_alive κ'.
  Proof.
    unfold lctx_lft_alive, lctx_lft_incl.
    intros Ha Hb. iIntros "#LC HL #HE".
    iDestruct (Hb with "HL HE") as "#Hb".
    iDestruct (Ha with "LC HL HE") as "Ha".
    iApply (guards_transitive with "Ha Hb").
  Qed.

  Lemma lctx_lft_alive_external κ κ':
    κ ⊑ₑ κ' ∈ E → lctx_lft_alive κ → lctx_lft_alive κ'.
  Proof.
    intros. by eapply lctx_lft_alive_incl, lctx_lft_incl_external.
  Qed.

  (* External lifetime context satisfiability *)

  Definition elctx_sat E' : Prop :=
    llctx_interp L -∗ □ (elctx_interp E -∗ elctx_interp E').

  Lemma elctx_sat_nil : elctx_sat [].
  Proof. by iIntros "_!>_". Qed.

  Lemma elctx_sat_lft_incl E' κ κ' :
    lctx_lft_incl κ κ' → elctx_sat E' → elctx_sat (κ ⊑ₑ κ' :: E').
  Proof.
    iIntros (Hκκ' HE') "HL".
    iDestruct (Hκκ' with "HL") as "#Hincl".
    iDestruct (HE' with "HL") as "#HE'".
    iClear "∗". iIntros "!> #HE". iSplit; by [iApply "Hincl"|iApply "HE'"].
  Qed.

  Lemma elctx_sat_app E1 E2 :
    elctx_sat E1 → elctx_sat E2 → elctx_sat (E1 ++ E2).
  Proof.
    iIntros (HE1 HE2) "HL".
    iDestruct (HE1 with "HL") as "#HE1".
    iDestruct (HE2 with "HL") as "#HE2".
    iClear "∗". iIntros "!> #HE".
    iDestruct ("HE1" with "HE") as "#$".
    iApply ("HE2" with "HE").
  Qed.

  Lemma elctx_sat_refl : elctx_sat E.
  Proof. iIntros "_ !> ?". done. Qed.

  Lemma elctx_sat_head E' κ κ' :
    elctx_sat (κ ⊑ₑ κ' :: E') → lctx_lft_incl κ κ'.
  Proof.
    iIntros (InE') "L". iDestruct (InE' with "L") as "#InE'"=>/=.
    iIntros "!> #E". iDestruct ("InE'" with "E") as "[$ _]".
  Qed.
  Lemma elctx_sat_tail E' e :
    elctx_sat (e :: E') → elctx_sat E'.
  Proof.
    iIntros (eE') "L". iDestruct (eE' with "L") as "#eE'"=>/=.
    iIntros "!> #E". iDestruct ("eE'" with "E") as "[_ $]".
  Qed.

  Lemma elctx_sat_app_l E₀ E₁ :
    elctx_sat (E₀ ++ E₁) → elctx_sat E₀.
  Proof.
    iIntros (E₀E₁) "L". iDestruct (E₀E₁ with "L") as "#E₀E₁".
    iIntros "!> #E". rewrite elctx_interp_app.
    iDestruct ("E₀E₁" with "E") as "[$ _]".
  Qed.
  Lemma elctx_sat_app_r E₀ E₁ :
    elctx_sat (E₀ ++ E₁) → elctx_sat E₁.
  Proof.
    iIntros (E₀E₁) "L". iDestruct (E₀E₁ with "L") as "#E₀E₁".
    iIntros "!> #E". rewrite elctx_interp_app.
    iDestruct ("E₀E₁" with "E") as "[_ $]".
  Qed.
  
  
End lft_contexts.

Arguments lctx_lft_incl {_ _ _ _} _ _ _ _.
Arguments lctx_lft_eq {_ _ _ _} _ _ _ _.
Arguments lctx_lft_alive {_ _ _ _} _ _ _.
Arguments elctx_sat {_ _ _ _} _ _ _.
Arguments lctx_lft_incl_incl {_ _ _ _ _ _} _ _.
(*Arguments lctx_lft_alive_tok {_ _ _ _ _} _ _ _.*)

(** Weakening the contexts: a local lifetime more, external assumptions more. *)
Section lctx_weaken.
  Context `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ}.

  Lemma lctx_lft_alive_cons E L x κ : lctx_lft_alive E L κ → lctx_lft_alive E (x :: L) κ.
  Proof.
    iIntros (H) "#LC [X L] #E". iDestruct (H with "LC L E") as "#G".
    iApply (guards_transitive with "[] G"). iApply guards_weaken_sep_r.
  Qed.

  Lemma elctx_sat_cons E L x E' : elctx_sat E L E' → elctx_sat E (x :: L) E'.
  Proof. iIntros (H) "[_ L]". by iApply H. Qed.

  Lemma elctx_sat_weaken E0 E L E' : elctx_sat E L E' → elctx_sat (E0 ++ E) L E'.
  Proof.
    iIntros (H) "L". iDestruct (H with "L") as "#H". iIntros "!> HE".
    rewrite elctx_interp_app. iDestruct "HE" as "[_ HE]". by iApply "H".
  Qed.
End lctx_weaken.

Lemma elctx_sat_submseteq `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ} E E' L :
  E' ⊆+ E → elctx_sat E L E'.
Proof. iIntros (HE') "_ !> H". by iApply big_sepL_submseteq. Qed.


(** * Counting: issuing and returning open tokens *)

(** Return the tokens [κl] to the context: each element's count goes down by one. *)
Inductive llctx_release : llctx → list lkey → llctx → Prop :=
| llctx_release_nil L : llctx_release L [] L
| llctx_release_cons L L' i κ κs n κl :
    L !! i = Some (κ ⊑ₗ{S n} κs) → llctx_release (<[i := κ ⊑ₗ{n} κs]> L) κl L' →
    llctx_release L ((κ, κs) :: κl) L'.

Section lft_count_ctx.
  Context `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ}.

  (** Issue open tokens [κl] that keep [κ] alive: the counts of the elements of [κ] and of
      all their parents go up ([L ⇝ L']). An entailment: no update is needed. Every unit of
      count is two token sets ([llctx_elt_interp]), so an open gets two copies of
      [lft_open κ κl]. *)
  Definition lctx_lft_alive_count (E: elctx) (L: llctx) (κ: lft) (κl: list lkey) (L': llctx)
    : Prop :=
    ⊢ lcnt_ctx -∗ elctx_interp E -∗ llctx_interp L -∗
      llctx_interp L' ∗ lft_open κ κl ∗ lft_open κ κl.

  Lemma lft_open_static : ⊢ lft_open static [].
  Proof.
    rewrite /lft_open /open_toks /=. iSplit; [done|]. iIntros "!>".
    rewrite -llftl_tok_unit_equiv. iApply guards_true.
  Qed.

  Lemma lft_open_intersect κ1 κ2 κl1 κl2 :
    lft_open κ1 κl1 -∗ lft_open κ2 κl2 -∗ lft_open (κ1 ⊓ κ2) (κl1 ++ κl2).
  Proof.
    iIntros "[T1 #G1] [T2 #G2]". rewrite /lft_open open_toks_app.
    iFrame "T1 T2". iIntros "!>".
    iApply guards_and_point; [exact: point_prop_llft_alive|by rewrite llftl_tok_inter_and| |].
    - iApply guards_transitive; [iApply guards_weaken_sep_l|done].
    - iApply guards_transitive; [iApply guards_weaken_sep_r|done].
  Qed.

  Lemma lft_open_local κ κs κl :
    lcnt_ctx -∗ open_tok (κ, κs) -∗ lft_open (lft_intersect_list κs) κl -∗
    lft_open κ ((κ, κs) :: κl).
  Proof.
    iIntros "#LC t [T #G]". rewrite /lft_open /open_toks /=. iFrame "t T". iIntros "!>".
    iDestruct (open_tok_guard (κ, κs) with "LC") as "#Gt".
    iApply (lcnt_R_guard _ (κ, κs)).
    - iApply guards_transitive; [iApply guards_weaken_sep_r|done].
    - iApply guards_transitive; [iApply guards_weaken_sep_l|done].
  Qed.

  Lemma lft_open_incl κ κ' κl : κ ⊑ κ' -∗ lft_open κ κl -∗ lft_open κ' κl.
  Proof.
    iIntros "#Hi [$ #G] !>". iApply (guards_transitive with "G Hi").
  Qed.

  Lemma lctx_lft_alive_count_static E L : lctx_lft_alive_count E L static [] L.
  Proof. iIntros "_ _ $". iSplit; iApply lft_open_static. Qed.

  Lemma lctx_lft_alive_count_intersect E L L1 L2 κ1 κ2 κl1 κl2 :
    lctx_lft_alive_count E L κ1 κl1 L1 → lctx_lft_alive_count E L1 κ2 κl2 L2 →
    lctx_lft_alive_count E L (κ1 ⊓ κ2) (κl1 ++ κl2) L2.
  Proof.
    iIntros (H1 H2) "#LC #E L". iDestruct (H1 with "LC E L") as "[L [O1 O1']]".
    iDestruct (H2 with "LC E L") as "[$ [O2 O2']]".
    iSplitL "O1 O2"; [iApply (lft_open_intersect with "O1 O2")|iApply (lft_open_intersect with "O1' O2'")].
  Qed.

  Lemma lctx_lft_alive_count_local E L L1 L' i κ κs m κl :
    lctx_lft_alive_count E L (lft_intersect_list κs) κl L1 →
    L1 !! i = Some (κ ⊑ₗ{m} κs) → L' = <[i := κ ⊑ₗ{S m} κs]> L1 →
    lctx_lft_alive_count E L κ ((κ, κs) :: κl) L'.
  Proof.
    iIntros (Hp Hi ->) "#LC #E L". iDestruct (Hp with "LC E L") as "[L1 [O O']]".
    rewrite /llctx_interp. iDestruct (big_sepL_insert_acc with "L1") as "[[%P C] Back]"; [done|].
    rewrite /= (open_count_issue _ (2 * m)) (open_count_issue _ (S (2 * m))).
    iDestruct "C" as "[[C t] t']".
    iDestruct ("Back" $! (κ ⊑ₗ{S m} κs) with "[C]") as "$".
    { rewrite /llctx_elt_interp. iSplit; [done|].
      rewrite (_ : 2 * (κ ⊑ₗ{S m} κs).2 = S (S (2 * m))); [done|simpl; lia]. }
    iSplitL "t O"; [iApply (lft_open_local with "LC t O")|iApply (lft_open_local with "LC t' O'")].
  Qed.

  Lemma lctx_lft_alive_count_incl E L κ κ' κl L' :
    lctx_lft_incl E L κ κ' → lctx_lft_alive_count E L κ κl L' →
    lctx_lft_alive_count E L κ' κl L'.
  Proof.
    iIntros (Hi Hc) "#LC #E L". iDestruct (Hi with "L") as "#Hi".
    iDestruct (Hc with "LC E L") as "[$ [O O']]". iDestruct ("Hi" with "E") as "#Hi'".
    iSplitL "O"; by iApply (lft_open_incl with "Hi'").
  Qed.

  (** Returning the two token sets of an open. *)
  Lemma llctx_release_sound L κl L' :
    llctx_release L κl L' → llctx_interp L -∗ open_toks κl -∗ open_toks κl -∗ llctx_interp L'.
  Proof.
    induction 1 as [|L L' i κ κs n κl Hi _ IH]; [by iIntros "$ _ _"|].
    iIntros "L [t T] [t' T']". iApply (IH with "[L t t'] T T'"). rewrite /llctx_interp.
    iDestruct (big_sepL_insert_acc with "L") as "[[%P C] Back]"; [done|].
    iApply ("Back" $! (κ ⊑ₗ{n} κs)). rewrite /llctx_elt_interp. iSplit; [done|].
    rewrite (_ : 2 * (κ ⊑ₗ{S n} κs).2 = S (S (2 * n))); [|simpl; lia].
    iApply (open_count_issue _ (2 * n)). iFrame "t'". iApply (open_count_issue _ (S (2 * n))).
    iFrame.
  Qed.
End lft_count_ctx.

Global Hint Resolve
     lctx_lft_incl_refl lctx_lft_incl_static lctx_lft_alive_intersect lctx_lft_incl_local'
     lctx_lft_incl_external' lctx_lft_incl_external_glb lctx_lft_incl_intersect
     lctx_lft_incl_intersect_l lctx_lft_incl_intersect_r
     lctx_lft_alive_static lctx_lft_alive_external lctx_lft_alive_local
     elctx_sat_nil elctx_sat_lft_incl elctx_sat_app elctx_sat_refl
  : lrust_typing.

Global Hint Resolve elctx_sat_submseteq | 100 : lrust_typing.

Global Hint Opaque elctx_sat lctx_lft_alive lctx_lft_incl : lrust_typing.

(** * Automation for the counting judgments

[solve_lctx_lft_alive_count] issues open tokens for a lifetime built from the elements of
[L] with [⊓] and [lft_intersect_list] (it looks each element up in [L] first, to know its
parents, then bumps the parents and the element); [solve_llctx_release] returns them. Both
compute the new context, so they can solve a premise whose output [L'] is an evar. *)
Section lft_count_solve.
  Context `{!invGS Σ, !llft_logicGS Σ, !lcntGS Σ}.

  Lemma lctx_lft_alive_count_nil E L : lctx_lft_alive_count E L (lft_intersect_list []) [] L.
  Proof. apply lctx_lft_alive_count_static. Qed.

  Lemma lctx_lft_alive_count_cons E L L1 L2 κ κs κl1 κl2 :
    lctx_lft_alive_count E L κ κl1 L1 →
    lctx_lft_alive_count E L1 (lft_intersect_list κs) κl2 L2 →
    lctx_lft_alive_count E L (lft_intersect_list (κ :: κs)) (κl1 ++ κl2) L2.
  Proof. apply lctx_lft_alive_count_intersect. Qed.

  Lemma lctx_lft_alive_count_local' E L L1 L' i j κ κs m n κl :
    L !! j = Some (κ ⊑ₗ{n} κs) →
    lctx_lft_alive_count E L (lft_intersect_list κs) κl L1 →
    L1 !! i = Some (κ ⊑ₗ{m} κs) → L' = <[i := κ ⊑ₗ{S m} κs]> L1 →
    lctx_lft_alive_count E L κ ((κ, κs) :: κl) L'.
  Proof. intros _. apply lctx_lft_alive_count_local. Qed.
End lft_count_solve.

Lemma llctx_lookup_here (x: llctx_elt) L : (x :: L) !! 0 = Some x.
Proof. done. Qed.
Lemma llctx_lookup_there (x y: llctx_elt) L i : L !! i = Some y → (x :: L) !! S i = Some y.
Proof. done. Qed.

Ltac solve_llctx_lookup :=
  first [ apply llctx_lookup_here | apply llctx_lookup_there; solve_llctx_lookup ].

Ltac solve_lctx_lft_alive_count :=
  lazymatch goal with
  | |- lctx_lft_alive_count _ _ (lft_intersect_list []) _ _ =>
      apply lctx_lft_alive_count_nil
  | |- lctx_lft_alive_count _ _ (lft_intersect_list (_ :: _)) _ _ =>
      eapply lctx_lft_alive_count_cons; [solve_lctx_lft_alive_count|solve_lctx_lft_alive_count]
  | |- lctx_lft_alive_count _ _ static _ _ => apply lctx_lft_alive_count_static
  | |- lctx_lft_alive_count _ _ (_ ⊓ _) _ _ =>
      eapply lctx_lft_alive_count_intersect; [solve_lctx_lft_alive_count|solve_lctx_lft_alive_count]
  | |- lctx_lft_alive_count _ _ _ _ _ =>
      eapply lctx_lft_alive_count_local';
        [solve_llctx_lookup|solve_lctx_lft_alive_count|solve_llctx_lookup|simpl; reflexivity]
  end.

Ltac solve_llctx_release :=
  lazymatch goal with
  | |- llctx_release _ [] _ => apply llctx_release_nil
  | |- llctx_release _ (_ :: _) _ =>
      eapply llctx_release_cons; [solve_llctx_lookup|simpl; solve_llctx_release]
  end.

Global Hint Extern 0 (lctx_lft_alive_count _ _ _ _ _) => solve_lctx_lft_alive_count : lrust_typing.
Global Hint Extern 0 (llctx_release _ _ _) => solve_llctx_release : lrust_typing.
