From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map saved_prop.
From lrust.lang Require Export proofmode heap.
From lrust.prophecy Require Import syn_type prophecy.
From lrust.typing Require Import uniq_cmra.
From lrust.lifetime Require Export lifetime_full guarded_bor.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

(** * The contents of memory as fancy bytes on GMB cells

(See [design_docs/guarded-mutable-borrows-plan.md].) The bytes owned by the parent of
a value ([bytes_own] in [typing/own.v]) are the _contents_ [gcont l m fv] (the
exact fancy bytes of the fancy value [fv] at [l], at the MiniRust type [m]):

  [gcont l m fv := ∃ R fbs, gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv]

- [gfbytes l fbs] owns the plain bytes of [fbs] at their locations ([inr b] at [l +ₗ i]);
  the positions of the cells ([inl _]) are not owned there;
- [gcells l m fv] owns the move right [gmb_a γ (l +ₗ o)] of every cell [FVCell g] of nonzero
  size embedded in [fv] (at its offset [o], following the structure of [m]), with the registry
  fact [gcell_reg g γ (mty_erase m')] that names its instance and the erased type of its
  sub-type [m'] (the registry records the types with their pointer types erased,
  [mty_erase]; [gcells_erase]); a zero-sized cell has only its
  registry fact there (its move right is in its permission, [gcell_perm]).

The registry of the cells ([gcells_ctx]: a ghost map [g ↦ (γ, m)] with persistent
fragments, and the instance invariants of all cells) is global; its ghost state is part of
[typeG] ([gcellsGS]), and it is allocated at adequacy ([gcells_ctx_alloc]).

The definitions of this file are those of the cell layer ([typing/gmb_cells.v], which has the
moves and the cell laws); they are here because [typeG] and the bytes of the types depend
on them. This file also has the masks of the bytes and ghost layers of the bodies of unique
borrows ([lazyB], [lazyE]). The layout of the cells of a fancy value ([mcells]), which
the byte-preserving maps of subtyping preserve ([syn_bincl]), is in [prophecy/syn_type.v]. *)

(** ** The registry *)
Definition gcellsN : namespace := nroot .@ "gcells".

(** The placement of the instances of the zero-sized cells ([gcell_perm]). *)
Definition gcell_zloc : thin_ptr := inhabitant.

(** The registry of the pins of the vtables ([vtpin_ctx]): a ghost map from the block of a
    vtable to the syntactic type, the model and the view of its impl ([vtpin_key]), and the
    name of a saved predicate of the predicates of the semantic type of the impl, whose
    arguments are [vtpin_arg] (see [typing/dyn.v]). *)
Definition vtpin_key : Type := { p : syn_type * syn_type & p.1 →ₛ p.2 }.
Definition vtpin_arg : Type := nat * lft * { ℭ : syn_type & ~~ℭ } * nat * nat * gname.
Definition vtpinN : namespace := nroot .@ "vtpin".

Class gcellsGS Σ := GCellsGS {
  (* The [b] side, tokens, witnesses and freezes of the cell instances (their [a] sides are
     in the camera of the byte region, [gcells_gmbG]). *)
  gcells_bgmbG : gmbG Σ thin_ptr FValue (list (positive + abyte));
  #[global] gcells_regG :: ghost_mapG Σ positive (gmb_name * mty);
  gcells_name : gname;
  #[global] gcells_vtpinG :: ghost_mapG Σ minirust.block (vtpin_key * gname);
  #[global] gcells_vtpredG :: savedPredG Σ vtpin_arg;
  vtpin_name : gname
}.

Class gcellsGpreS Σ := GCellsGpreS {
  #[global] gcells_pre_gmbG :: gmbG Σ thin_ptr FValue (list (positive + abyte));
  #[global] gcells_pre_regG :: ghost_mapG Σ positive (gmb_name * mty);
  #[global] gcells_pre_vtpinG :: ghost_mapG Σ minirust.block (vtpin_key * gname);
  #[global] gcells_pre_vtpredG :: savedPredG Σ vtpin_arg
}.

Definition gcellsΣ : gFunctors := #[gmbΣ thin_ptr FValue (list (positive + abyte)); ghost_mapΣ positive (gmb_name * mty);
  ghost_mapΣ minirust.block (vtpin_key * gname); savedPredΣ vtpin_arg].

Global Instance subG_gcellsGpreS {Σ} : subG gcellsΣ Σ → gcellsGpreS Σ.
Proof. solve_inG. Qed.

(** The cell instances keep their [a] sides (the move rights [gca]) in the camera of the byte
    region ([heap_cell_astore], [lang/heap.v]), at the key of the cell id ([gcell_reg]). *)
Global Instance gcells_gmbG `{!heapGS Σ, !gcellsGS Σ} : gmbG Σ thin_ptr FValue (list (positive + abyte)) := {|
  gmb_aG := heap_cell_astore;
  gmb_bG := @gmb_bG _ _ _ _ gcells_bgmbG;
  gmb_tokG := @gmb_tokG _ _ _ _ gcells_bgmbG;
  gmb_wG := @gmb_wG _ _ _ _ gcells_bgmbG;
  gmb_fG := @gmb_fG _ _ _ _ gcells_bgmbG |}.

(** ** Masks

The bodies of unique borrows ([typing/uniq_util.v]) hold the ownership of their contents in
a lazy update with the mask [lazyE] (the _ghost layer_), and the bytes of their contents in
an update with the mask [lazyB] (the _bytes layer_), which can be forced with dead tokens
only. [lazyE] contains [↑gmbN], so that the ghost layer can take the settle lock of a cell;
[lazyB] does not. *)
Definition lazyE : coPset := ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN.

(** For masks given as complements ([⊤ ∖ ↑advN], ...): the union of the four namespaces is
    beyond the depth of [solve_ndisj]. *)
Lemma lazyE_subseteq E : ↑Nllft ⊆ E → ↑prophN ⊆ E → ↑uniqN ⊆ E → ↑gmbN ⊆ E → lazyE ⊆ E.
Proof. intros. rewrite /lazyE. set_solver. Qed.

Ltac solve_lazyE :=
  repeat apply union_least; try (apply lazyE_subseteq); solve_ndisj.

Lemma lazyE_NllftUsr : ↑NllftUsr ∪ ↑NllftUsr2 ⊆ lazyE.
Proof. rewrite /lazyE /NllftUsr /NllftUsr2. solve_ndisj. Qed.

Lemma lazyE_NllftG : ↑NllftG ⊆ lazyE.
Proof. rewrite /lazyE /NllftG. solve_ndisj. Qed.

Definition lazyB : coPset := ↑Nllft ∪ ↑prophN ∪ ↑uniqN.

Lemma lazyB_lazyE : lazyB ⊆ lazyE.
Proof. rewrite /lazyB /lazyE. set_solver. Qed.

Lemma lazyB_Nllft : ↑Nllft ⊆ lazyB.
Proof. rewrite /lazyB. set_solver. Qed.

Lemma lazyB_NllftG : ↑NllftG ⊆ lazyB.
Proof. rewrite /lazyB /NllftG. solve_ndisj. Qed.

Lemma lazyE_gcellsN : lazyE ## ↑gcellsN.
Proof. rewrite /lazyE /gcellsN /gmbN /uniqN /NllftUsr /prophN /Nllft. solve_ndisj. Qed.

(** Shortcuts for [solve_ndisj] ([prophN] is inside [Nllft], so it can be skipped). *)
Lemma lazyE_disj (E: coPset) : ↑Nllft ## E → ↑uniqN ## E → ↑gmbN ## E → lazyE ## E.
Proof.
  intros. assert (↑prophN ⊆ (↑Nllft : coPset)) by (rewrite /prophN /Nllft; solve_ndisj).
  rewrite /lazyE. set_solver.
Qed.
Lemma lazyB_disj (E: coPset) : ↑Nllft ## E → ↑uniqN ## E → lazyB ## E.
Proof.
  intros. assert (↑prophN ⊆ (↑Nllft : coPset)) by (rewrite /prophN /Nllft; solve_ndisj).
  rewrite /lazyB. set_solver.
Qed.
Global Hint Resolve lazyE_disj lazyB_disj : ndisj.

(** The layout of the cells of a fancy value ([mcells], [mshift]) is in
    [prophecy/syn_type.v], next to the byte-preserving maps ([syn_bincl]). *)

Lemma Forall_concat_imap {A B} (P: B → Prop) (f: nat → A → list B) (xs: list A) :
  (∀ k x, xs !! k = Some x → Forall P (f k x)) → Forall P (concat (imap f xs)).
Proof.
  revert f. induction xs as [|x xs IH]; intros f Hf; [constructor|].
  rewrite imap_cons /=. apply Forall_app. split; [by apply (Hf 0%nat)|].
  apply IH. intros k y Hk. by apply (Hf (S k)).
Qed.

Lemma Forall_concat_fmap {A B} (P: B → Prop) (f: A → list B) (xs: list A) :
  (∀ j x, xs !! j = Some x → Forall P (f x)) → Forall P (concat (f <$> xs)).
Proof.
  induction xs as [|x xs IH]; intros Hf; [constructor|]. simpl. apply Forall_app.
  split; [by apply (Hf 0%nat)|]. apply IH. intros j y Hj. by apply (Hf (S j)).
Qed.

Lemma Forall_mshift (P: nat * positive * mty → Prop) o cl :
  Forall (λ c, P ((o + c.1.1)%nat, c.1.2, c.2)) cl → Forall P (mshift o cl).
Proof. intros H. rewrite /mshift Forall_fmap. done. Qed.

(** Only an uninhabited type erases to an uninhabited type. *)
Lemma mty_erase_never_inv m a : mty_erase m = never_mty a → m = never_mty a.
Proof.
  destruct m as [| |pt|fs sz al|vars d sz al|fs chs sz al]; try done.
  rewrite mty_erase_enum /never_mty. intros [= Hv -> -> ->].
  destruct vars; [done|discriminate].
Qed.

(** The cells of a value of nonzero size lie within its bytes. *)
Lemma frepr_mcells_bound R m fbs fv :
  reg_wf R → frepr R m fbs fv →
  Forall (λ c, mty_size c.2 ≠ 0%nat → (c.1.1 + mty_size c.2 ≤ length fbs)%nat) (mcells m fv).
Proof.
  intros HR. induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
    |vars d sz al fbs t vm o tg w Hlen Hd Ht0 Hvm Hw IH Hpad Hrd
    |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad].
  - simpl. apply Forall_singleton. intros _. rewrite length_fmap /=. by rewrite (reg_wf_length _ _ _ _ HR Hg) mty_size_erase.
  - rewrite mcells_lift. constructor.
  - rewrite mcells_tuple. apply Forall_concat_imap. intros k fvk Hk.
    destruct (fs !! k) as [[o fm]|] eqn:Hf; [|constructor].
    apply Forall_mshift. eapply Forall_impl; [exact (IH k (o, fm) fvk Hf Hk)|].
    intros c Hc Hs. specialize (Hc Hs). simpl in Hc.
    rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
  - rewrite mcells_enum Hvm. apply Forall_mshift. eapply Forall_impl; [exact IH|].
    intros c Hc Hs. specialize (Hc Hs). rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
  - rewrite mcells_union. apply Forall_concat_fmap. intros j e Hj.
    destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hj) as ([o fm] & Hf & Hef). rewrite Hef.
    apply Forall_mshift. eapply Forall_impl; [exact (IH j e (o, fm) Hj Hf)|].
    intros c Hc Hs. specialize (Hc Hs). simpl in Hc.
    rewrite /list_slice length_take length_drop in Hc. simpl in Hs |- *. lia.
Qed.

Section gcells_defs.
  Context `{!lrustGS Σ, !llft_logicGS Σ, !gcellsGS Σ}.
  Implicit Types (l : thin_ptr) (m : mty) (fv : FValue) (fbs : list (positive + abyte)).

  (** The move right of a cell (the placement is a location, the contents a fancy value). *)
  Notation gca γ l := (gmb_a (S:=thin_ptr) (T:=FValue) γ l).

  (** The registry: the cell [g] is the instance [γ], with contents of MiniRust type [m].
      The key of the [a] side of [γ] is [g] ([gmb_a_name γ = g], [gcell_create]). One fact
      about [m] is recorded: it is not an uninhabited type [never_mty a] (a cell
      is created from contents of type [m], and nothing is represented at [never_mty a],
      [frepr_never_false]). (The key encoded in the id, [pcell_key g], is chosen at
      creation, [gcell_create]; the facts about it are in the types of the cell and of its
      permission, [typing/pcell.v].) *)
  Definition gcell_reg (g : positive) (γ : gmb_name) (m : mty) : iProp Σ :=
    g ↪[gcells_name]□ (γ, m) ∗ ⌜(∀ a, m ≠ never_mty a) ∧ gmb_a_name γ = g ∧
      (mty_size m = 0 → ∃ v, decode_value m [] = Some v)⌝.

  (** The move right of a cell of type [m] at [l], as owned by its bytes: the move right
      [gca γ l] for a cell of nonzero size; nothing for a zero-sized cell, whose contents
      have no bytes (its move right is held by its permission, [gcell_perm]). *)
  Definition gcell_mr (γ : gmb_name) (m : mty) (l : thin_ptr) : iProp Σ :=
    (if decide (mty_size m = 0) then True else gca γ l)%I.

  (** The allocation witness of the bytes of a cell of type [m] at [l] (nothing for a
      zero-sized cell). *)
  Definition gcell_wit (m : mty) (l : thin_ptr) : iProp Σ :=
    (if decide (mty_size m = 0) then True else thin_ptr_in_alloc l)%I.

  (** The permission of a cell of type [m] at the contents [fv]: the [b] side of its
      instance; for a zero-sized cell also its move right, at the fixed placement
      [gcell_zloc] (the contents of a zero-sized cell do not depend on their location,
      [gcont_c_zst_thin_ptr]). *)
  Definition gcell_perm (γ : gmb_name) (m : mty) (fv : FValue) : iProp Σ :=
    (if decide (mty_size m = 0) then gca γ gcell_zloc ∗ gmb_b (S:=thin_ptr) γ fv else gmb_b (S:=thin_ptr) γ fv)%I.

  (** Plain bytes of fancy bytes, at their locations; a byte of a cell owns only the
      allocation witness of its location (its byte is with the cell). *)
  Definition gfb l (fb : positive + abyte) : iProp Σ :=
    match fb with inl _ => thin_ptr_in_alloc l | inr b => l ↦b [b] end.
  Definition gfbytes l fbs : iProp Σ := [∗ list] i ↦ fb ∈ fbs, gfb (l +ₗ i) fb.

  (** The move rights of the cells of nonzero size nested in [fv], at their locations
      (following the structure of [m]), and the registry facts of all of them. *)
  Fixpoint gcells l m fv {struct fv} : iProp Σ :=
    match fv with
    | FVCell g => ∃ γ, gcell_reg g γ (mty_erase m) ∗ gcell_mr γ m l
    | FVTuple fvs =>
        match m with
        | MTuple fs _ _ =>
            (fix go (k : nat) (fvs : list FValue) : iProp Σ :=
               match fvs with
               | [] => True
               | fv :: fvs =>
                   match fs !! k with Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm fv | None => True end ∗
                   go (S k) fvs
               end) 0%nat fvs
        | _ => True
        end
    | FVVariant t d =>
        match m with
        | MEnum vars _ _ _ =>
            match vars !! Z.to_nat t with Some (vm, o, _) => gcells (l +ₗ Z.of_nat o) vm d | None => True end
        | _ => True
        end
    | FVUnion _ ces =>
        match m with
        | MUnion fs _ _ _ =>
            (fix go (ces : list (nat * FValue)) : iProp Σ :=
               match ces with
               | [] => True
               | (k, fv) :: ces =>
                   match fs !! k with Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm fv | None => True end ∗
                   go ces
               end) ces
        | _ => True
        end
    | _ => True
    end%I.

  (** The contents of a cell of type [m] at [l]: the exact fancy bytes of [fv]. *)
  Definition gcont l m fv : iProp Σ :=
    ∃ (R : gmap positive (mty * list positive)) fbs,
      gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv.
  (** The contents at the fancy bytes [fbs] (the _exact contents_ of a cell instance: the
      instance records [fbs] with the value [fv], so that a freeze can fix them,
      [gmb_freeze]). *)
  Definition gcont_c m : thin_ptr → FValue → list (positive + abyte) → iProp Σ := λ l fv fbs,
    (∃ (R : gmap positive (mty * list positive)),
      gfbytes l fbs ∗ ⌜frepr R m fbs fv ∧ reg_wf R⌝ ∗ gcells l m fv)%I.

  Lemma gcont_c_ex l m fv : gcont l m fv ⊣⊢ gmb_c (gcont_c m) l fv.
  Proof.
    rewrite /gcont /gmb_c /gcont_c. iSplit.
    - iIntros "(%R & %fbs & H)". iExists fbs, R. iFrame.
    - iIntros "(%fbs & %R & H)". iExists R, fbs. iFrame.
  Qed.

  Lemma gcont_of_c l m fv fbs : gcont_c m l fv fbs -∗ gcont l m fv.
  Proof. rewrite gcont_c_ex. iIntros "C". by iExists fbs. Qed.

  (** Exact contents are at the canonical labels of their value, with their plain bytes
      ([frepr_canon]). *)
  Lemma gcont_c_canon l m fv fbs bs :
    mty_wf m → length bs = length fbs → (∀ i b, fbs !! i = Some (inr b) → bs !! i = Some b) →
    gcont_c m l fv fbs -∗ gcont_c m l fv (fb_mix (fv_fbytes m fv) bs).
  Proof.
    iIntros (Hwf Hlen Hag) "(%R & Hfb & [%Hrep %HR] & C)".
    rewrite -(frepr_canon R m fbs fv bs) //. iExists R. by iFrame.
  Qed.

  (** The registry invariant: the authority of the registry, and the instance invariants of
      the registered cells (whose bytes mask is [lazyB]). *)
  Definition gcells_inv : iProp Σ :=
    ∃ Reg : gmap positive (gmb_name * mty), ghost_map_auth gcells_name 1 Reg ∗
      [∗ map] g ↦ e ∈ Reg, gmb_inv (gcont_c e.2) e.1 ∗ ⌜gmb_bmask e.1 = lazyB⌝.
  (** The invariant of the pins of the vtables: the authority of their registry, whose keys
      are blocks of the function heap. *)
  Definition vtpin_inv : iProp Σ :=
    ∃ X : gset minirust.block, (∃ mp, ⌜dom mp = X⌝ ∗ ghost_map_auth vtpin_name 1 mp) ∗
      [∗ set] b ∈ X, ∃ e : Z * fn_entry, b ↪[heap_fns_name]□ e.
  Definition vtpin_ctx : iProp Σ := inv vtpinN vtpin_inv.
  (** The global invariants: the registry of the cells and that of the pins of the
      vtables. *)
  Definition gcells_ctx : iProp Σ := inv gcellsN gcells_inv ∗ vtpin_ctx.

  Global Instance gcell_reg_persistent g γ m : Persistent (gcell_reg g γ m).
  Proof. apply _. Qed.
  Global Instance gcell_reg_timeless g γ m : Timeless (gcell_reg g γ m).
  Proof. apply _. Qed.
  Global Instance gcells_ctx_persistent : Persistent gcells_ctx.
  Proof. apply _. Qed.
  Global Instance gcell_mr_timeless γ m l : Timeless (gcell_mr γ m l).
  Proof. rewrite /gcell_mr. case_decide; apply _. Qed.
  Global Instance gcell_perm_timeless γ m fv : Timeless (gcell_perm γ m fv).
  Proof. rewrite /gcell_perm. case_decide; apply _. Qed.
  Global Instance gcell_wit_persistent m l : Persistent (gcell_wit m l).
  Proof. rewrite /gcell_wit. case_decide; apply _. Qed.
  Global Instance gcell_wit_timeless m l : Timeless (gcell_wit m l).
  Proof. rewrite /gcell_wit. case_decide; apply _. Qed.

  Lemma gcell_mr_zst γ m l : mty_size m = 0 → gcell_mr γ m l ⊣⊢ True.
  Proof. intros. rewrite /gcell_mr decide_True //. Qed.
  Lemma gcell_mr_zst_intro γ m l : mty_size m = 0 → ⊢ gcell_mr γ m l.
  Proof. intros. rewrite /gcell_mr decide_True //. Qed.
  Lemma gcell_mr_nz γ m l : mty_size m ≠ 0 → gcell_mr γ m l ⊣⊢ gca γ l.
  Proof. intros. rewrite /gcell_mr decide_False //. Qed.
  Lemma gcell_wit_nz m l : mty_size m ≠ 0 → gcell_wit m l ⊣⊢ thin_ptr_in_alloc l.
  Proof. intros. rewrite /gcell_wit decide_False //. Qed.
  Lemma gcell_perm_zst γ m fv :
    mty_size m = 0 → gcell_perm γ m fv ⊣⊢ gca γ gcell_zloc ∗ gmb_b (S:=thin_ptr) γ fv.
  Proof. intros. rewrite /gcell_perm decide_True //. Qed.
  Lemma gcell_perm_nz γ m fv : mty_size m ≠ 0 → gcell_perm γ m fv ⊣⊢ gmb_b (S:=thin_ptr) γ fv.
  Proof. intros. rewrite /gcell_perm decide_False //. Qed.
  Global Instance gfb_timeless l fb : Timeless (gfb l fb).
  Proof. destruct fb; apply _. Qed.
  Global Instance gfbytes_timeless l fbs : Timeless (gfbytes l fbs).
  Proof. apply _. Qed.

  Lemma gcells_tuple l fs sz al fvs :
    gcells l (MTuple fs sz al) (FVTuple fvs) ⊣⊢
    [∗ list] k ↦ fv ∈ fvs, match fs !! k with Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm fv | None => True end.
  Proof.
    assert (∀ k1, (fix go (k : nat) (fvs : list FValue) : iProp Σ :=
               match fvs with
               | [] => True
               | fv :: fvs =>
                   match fs !! k with Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm fv | None => True end ∗
                   go (S k) fvs
               end) k1 fvs ⊣⊢
      [∗ list] k ↦ fv ∈ fvs, match fs !! (k1 + k)%nat with
        Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm fv | None => True end) as Hgo.
    { induction fvs as [|fv fvs IH]; intros k1; simpl; [done|].
      rewrite Nat.add_0_r IH. do 3 f_equiv. by rewrite Nat.add_succ_r. }
    exact (Hgo 0%nat).
  Qed.

  Lemma gcells_enum l vars dc sz al t d :
    gcells l (MEnum vars dc sz al) (FVVariant t d) ⊣⊢
    match vars !! Z.to_nat t with Some (vm, o, _) => gcells (l +ₗ Z.of_nat o) vm d | None => True end.
  Proof. done. Qed.

  (** The cells of a union: those of its cell entries, at the offsets of their fields. *)
  Lemma gcells_union l fs chs sz al cs ces :
    gcells l (MUnion fs chs sz al) (FVUnion cs ces) ⊣⊢
    [∗ list] e ∈ ces, match fs !! e.1 with Some (o, fm) => gcells (l +ₗ Z.of_nat o) fm e.2 | None => True end.
  Proof. induction ces as [|[k fv] ces IH]; [done|]. by rewrite /= -IH. Qed.

  Global Instance gcells_timeless l m fv : Timeless (gcells l m fv).
  Proof.
    revert l m. induction fv as [z|b|lp|lp pm|fvs IH|t d IH|g|cs ces IH|vtable mv fv IH] using FValue_ind'; intros l m; simpl;
      try apply _.
    - destruct m as [| | |fs sz al| |]; try apply _. generalize 0%nat.
      induction IH as [|fv fvs Hfv _ IH']; intros k; [apply _|].
      apply bi.sep_timeless; [|apply IH']. destruct (fs !! k) as [[o fm]|]; [apply Hfv|apply _].
    - destruct m as [| | | | |fs chs sz al]; try apply _.
      induction IH as [|[k fv] ces Hfv _ IH']; [apply _|].
      apply bi.sep_timeless; [|apply IH']. destruct (fs !! k) as [[o fm]|]; [apply Hfv|apply _].
  Qed.

  Global Instance gcont_timeless l m fv : Timeless (gcont l m fv).
  Proof. apply _. Qed.
  Global Instance gcont_c_timeless m l fv fbs : Timeless (gcont_c m l fv fbs).
  Proof. apply _. Qed.

  (** A value without cells has no cells. *)
  Lemma gcells_lift l m v : ⊢ gcells l m (fv_lift v).
  Proof.
    revert l m. induction v as [z|b|lp|lp pm|vs IH|t d IH|cs] using Value_ind'; intros l m;
      try (by rewrite /=); try (by destruct m).
    - destruct m as [| | |fs sz al| |]; try (by rewrite /=).
      rewrite /fv_lift -/fv_lift gcells_tuple. iApply big_sepL_intro. iIntros "!>" (k fv Hk).
      rewrite list_lookup_fmap in Hk. destruct (vs !! k) as [vk|] eqn:Hvk; [|done].
      simpl in Hk. injection Hk as <-.
      destruct (fs !! k) as [[o fm]|]; [|done]. iApply (Forall_lookup_1 _ _ _ _ IH Hvk).
    - destruct m as [| | | |vars dc sz al|]; try (by rewrite /=). rewrite /fv_lift -/fv_lift gcells_enum.
      destruct (vars !! _) as [[[??]?]|]; [iApply IH|done].
  Qed.

  Lemma gcells_lift_iff l m v : gcells l m (fv_lift v) ⊣⊢ True.
  Proof. iSplit; [by iIntros|]. iIntros "_". iApply gcells_lift. Qed.

  (** The cells, as a list ([mcells]). *)
  Definition gcell_at l (c : nat * positive * mty) : iProp Σ :=
    ∃ γ, gcell_reg c.1.2 γ (mty_erase c.2) ∗ gcell_mr γ c.2 (l +ₗ Z.of_nat c.1.1).

  Lemma gcell_at_shift l o c : gcell_at (l +ₗ Z.of_nat o) c ⊣⊢ gcell_at l ((o + c.1.1)%nat, c.1.2, c.2).
  Proof. rewrite /gcell_at /= shift_thin_ptr_assoc_nat. done. Qed.

  Lemma big_sepL_concat_imap {A B} (h : nat → A → list B) (P : B → iProp Σ) (xs : list A) :
    ([∗ list] c ∈ concat (imap h xs), P c) ⊣⊢ [∗ list] k ↦ x ∈ xs, [∗ list] c ∈ h k x, P c.
  Proof.
    revert h. induction xs as [|x xs IH]; intros h; [done|].
    rewrite imap_cons /= big_sepL_app IH. done.
  Qed.

  Lemma gcells_mcells l m fv : gcells l m fv ⊣⊢ [∗ list] c ∈ mcells m fv, gcell_at l c.
  Proof.
    revert l m. induction fv as [z|b|lp|lp pm|fvs IH|t d IH|g|cs ces IH|vtable mv fv IH] using FValue_ind'; intros l m.
    1-4: simpl; rewrite ?big_sepL_nil; iSplit; by iIntros.
    - destruct m as [| | |fs sz al| |]; try (simpl; rewrite ?big_sepL_nil; iSplit; by iIntros).
      rewrite gcells_tuple mcells_tuple big_sepL_concat_imap.
      apply big_sepL_proper=> k fvk Hk. destruct (fs !! k) as [[o fm]|]; [|simpl; rewrite ?big_sepL_nil; iSplit; by iIntros].
      rewrite (Forall_lookup_1 _ _ _ _ IH Hk) /mshift big_sepL_fmap.
      apply big_sepL_proper=> j c _. by rewrite gcell_at_shift.
    - destruct m as [| | | |vars dc sz al|]; try (simpl; rewrite ?big_sepL_nil; iSplit; by iIntros).
      rewrite gcells_enum mcells_enum.
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|]; [|simpl; rewrite ?big_sepL_nil; iSplit; by iIntros].
      rewrite IH /mshift big_sepL_fmap. apply big_sepL_proper=> j c _. by rewrite gcell_at_shift.
    - rewrite /= /gcell_at /= shift_thin_ptr_0 right_id. done.
    - destruct m as [| | | | |fs chs sz al]; try (simpl; rewrite ?big_sepL_nil; iSplit; by iIntros).
      rewrite gcells_union mcells_union. induction IH as [|e ces He _ IH']; [done|].
      rewrite /= big_sepL_app IH'. f_equiv.
      destruct (fs !! e.1) as [[o fm]|]; [|simpl; rewrite ?big_sepL_nil; iSplit; by iIntros].
      rewrite He /mshift big_sepL_fmap. apply big_sepL_proper=> j c _. by rewrite gcell_at_shift.
      done.
    - simpl; rewrite ?big_sepL_nil; iSplit; by iIntros.
  Qed.

  (** The cells of contents are invariant under the erasure of the pointer types (the
      registry records erased types). *)
  Lemma gcell_mr_erase γ m l : gcell_mr γ (mty_erase m) l ⊣⊢ gcell_mr γ m l.
  Proof. by rewrite /gcell_mr mty_size_erase. Qed.

  Lemma gcells_erase l m fv : gcells l (mty_erase m) fv ⊣⊢ gcells l m fv.
  Proof.
    revert l m. induction fv as [z|b|lp|lp pm|fvs IH|t d IH|g|cs ces IH|vtable mv fv IH] using FValue_ind'; intros l m.
    1-4: by destruct m.
    - destruct m as [| |pt|fs sz al| |]; try done.
      rewrite mty_erase_tuple !gcells_tuple. apply big_sepL_proper=> k fvk Hk.
      rewrite /fields_erase list_lookup_fmap. destruct (fs !! k) as [[o fm]|]; [|done].
      apply (Forall_lookup_1 _ _ _ _ IH Hk).
    - destruct m as [| |pt| |vars dc sz al|]; try done.
      rewrite mty_erase_enum !gcells_enum /vars_erase list_lookup_fmap.
      destruct (vars !! Z.to_nat t) as [[[vm o] tg]|]; [apply IH|done].
    - rewrite /= mty_erase_idem. by setoid_rewrite gcell_mr_erase.
    - destruct m as [| |pt| | |fs chs sz al]; try done.
      rewrite mty_erase_union !gcells_union. apply big_sepL_proper=> j e Hj.
      rewrite /fields_erase list_lookup_fmap. destruct (fs !! e.1) as [[o fm]|]; [|done].
      apply (Forall_lookup_1 _ _ _ _ IH Hj).
    - by destruct m.
  Qed.

  Lemma gcont_c_erase m l fv fbs : gcont_c (mty_erase m) l fv fbs ⊣⊢ gcont_c m l fv fbs.
  Proof. rewrite /gcont_c. by setoid_rewrite frepr_erase; setoid_rewrite gcells_erase. Qed.

  Lemma gcont_erase l m fv : gcont l (mty_erase m) fv ⊣⊢ gcont l m fv.
  Proof. rewrite /gcont. by setoid_rewrite frepr_erase; setoid_rewrite gcells_erase. Qed.

  (** ** Bytes at their locations *)
  Lemma heap_mapsto_bytes_pos l bs : l ↦b bs ⊣⊢ [∗ list] i ↦ b ∈ bs, (l +ₗ i) ↦b [b].
  Proof.
    revert l. induction bs as [|b bs IH]; intros l.
    - by rewrite heap_mapsto_bytes_nil.
    - rewrite heap_mapsto_bytes_cons big_sepL_cons shift_thin_ptr_0_nat IH. f_equiv.
      apply big_sepL_proper=> i b' _. by rewrite shift_thin_ptr_S.
  Qed.

  Lemma gfbytes_bytes l bs : gfbytes l (inr <$> bs) ⊣⊢ l ↦b bs.
  Proof. by rewrite /gfbytes big_sepL_fmap heap_mapsto_bytes_pos. Qed.

  Lemma gfbytes_cells l cs : cs ≠ [] → gfbytes l (inl <$> cs) ⊣⊢ thin_ptr_in_alloc l.
  Proof.
    intros Hcs. rewrite /gfbytes big_sepL_fmap /=. iSplit.
    - destruct cs; [done|]. rewrite big_sepL_cons ?shift_thin_ptr_0_nat ?shift_thin_ptr_0.
      by iIntros "[$ _]".
    - iIntros "#H". iApply big_sepL_intro. iIntros "!>" (i c _).
      iApply (thin_ptr_in_alloc_shift with "H"). lia.
  Qed.

  (** Non-empty fancy bytes give the allocation witness of their location. *)
  Lemma gfb_in_alloc l fb : gfb l fb ⊢ gfb l fb ∗ thin_ptr_in_alloc l.
  Proof. destruct fb; simpl; [by iIntros "#$"|]. by apply heap_mapsto_bytes_in_alloc. Qed.

  Lemma gfbytes_in_alloc l fbs : fbs ≠ [] → gfbytes l fbs ⊢ gfbytes l fbs ∗ thin_ptr_in_alloc l.
  Proof.
    destruct fbs as [|fb fbs]; [done|]. intros _.
    rewrite /gfbytes !big_sepL_cons ?shift_thin_ptr_0_nat ?shift_thin_ptr_0.
    iIntros "[H $]". by iApply gfb_in_alloc.
  Qed.

  Lemma gfbytes_app l fbs1 fbs2 :
    gfbytes l (fbs1 ++ fbs2) ⊣⊢ gfbytes l fbs1 ∗ gfbytes (l +ₗ length fbs1) fbs2.
  Proof.
    rewrite /gfbytes big_sepL_app. f_equiv. apply big_sepL_proper=> j fb _.
    by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  Lemma heap_mapsto_bytes_pos_shift l (o : nat) bs :
    (l +ₗ o) ↦b bs ⊣⊢ [∗ list] j ↦ b ∈ bs, (l +ₗ (o + j)%nat) ↦b [b].
  Proof. rewrite heap_mapsto_bytes_pos. apply big_sepL_proper=> j b _. by rewrite shift_thin_ptr_assoc_nat. Qed.

  Lemma gfbytes_shift l (o : nat) fbs :
    gfbytes (l +ₗ o) fbs ⊣⊢ [∗ list] j ↦ fb ∈ fbs, gfb (l +ₗ (o + j)%nat) fb.
  Proof. apply big_sepL_proper=> j b _. by rewrite shift_thin_ptr_assoc_nat. Qed.

  (** The fancy bytes before, at and after the slice [list_slice o n fbs]. *)
  Lemma gfbytes_slice l fbs (o n : nat) :
    (o + n ≤ length fbs)%nat →
    gfbytes l fbs ⊣⊢ gfbytes l (take o fbs) ∗ gfbytes (l +ₗ o) (list_slice o n fbs) ∗
      gfbytes (l +ₗ (o + n)%nat) (drop (o + n) fbs).
  Proof.
    intros Hle. rewrite -{1}(take_drop o fbs) -{1}(take_drop n (drop o fbs)) drop_drop.
    rewrite !gfbytes_app /list_slice length_take length_take length_drop.
    rewrite (_ : (o `min` length fbs) = o)%nat; [|lia].
    rewrite (_ : (n `min` (length fbs - o)) = n)%nat; [|lia].
    by rewrite shift_thin_ptr_assoc_nat.
  Qed.

  (** The cells of a sub-value ([fv_sub]: a field or a payload, at the offset [o]). *)
  Lemma gcells_sub l m fv o m' fv' :
    fv_sub m fv o m' fv' →
    gcells l m fv -∗ gcells (l +ₗ o) m' fv' ∗ (gcells (l +ₗ o) m' fv' -∗ gcells l m fv).
  Proof.
    intros Hsub. revert l.
    induction Hsub as [m fv|fs sz al fvs k offset fm fvk o m' fv' Hk Hfvk Hsub IH
      |vars d sz al t w vm offset tg o m' fv' Hvm Hsub IH]; intros l.
    - rewrite shift_thin_ptr_0_nat. iIntros "$". by iIntros "$".
    - rewrite gcells_tuple. iIntros "H".
      iDestruct (big_sepL_lookup_acc with "H") as "[Hk Cl]"; [done|].
      iEval (rewrite Hk) in "Hk". iEval (rewrite Hk) in "Cl".
      iDestruct (IH with "Hk") as "[H' Cl']". rewrite shift_thin_ptr_assoc_nat. iFrame "H'".
      iIntros "H'". iApply "Cl". by iApply "Cl'".
    - rewrite gcells_enum Hvm. iIntros "H". iDestruct (IH with "H") as "[H' Cl]".
      rewrite shift_thin_ptr_assoc_nat. iFrame "H'". iIntros "H'". iApply "Cl".
      done.
  Qed.

  (** The cells of the field [k] of a union (at the offset [o]), if it is a cell entry or a
      value without cells. *)
  Lemma gcells_union_field R l fs chs sz al fbs cs ces k o fm fv' :
    fs !! k = Some (o, fm) → frepr R fm (list_slice o (mty_size fm) fbs) fv' →
    fv_cells fv' = [] ∨ (k, fv') ∈ ces →
    gcells l (MUnion fs chs sz al) (FVUnion cs ces) -∗
      gcells (l +ₗ o) fm fv' ∗ (gcells (l +ₗ o) fm fv' -∗ gcells l (MUnion fs chs sz al) (FVUnion cs ces)).
  Proof.
    intros Hk Hrep [Hnc|Hin].
    - destruct (fv_nocells_lift _ _ _ _ Hrep Hnc) as [v ->]. iIntros "C". iSplitR.
      + iApply gcells_lift.
      + by iIntros "_".
    - apply elem_of_list_lookup in Hin as [j Hj]. rewrite gcells_union. iIntros "C".
      iDestruct (big_sepL_lookup_acc with "C") as "[Cj Cl]"; [done|].
      iEval (rewrite /= Hk) in "Cj". iFrame "Cj". iIntros "Cj". iApply "Cl". by rewrite /= Hk.
  Qed.

  (** ** Values without cells *)
  Lemma gcont_c_of_bytes l m bs v :
    decode_value m bs = Some v → l ↦b bs -∗ gcont_c m l (fv_lift v) (inr <$> bs).
  Proof.
    iIntros (Hd) "Hbs". iExists ∅. rewrite gfbytes_bytes. iFrame "Hbs". iSplit.
    - iPureIntro. split; [by constructor|]. by intros ???.
    - iApply gcells_lift.
  Qed.

  Lemma gcont_of_bytes l m bs v : decode_value m bs = Some v → l ↦b bs -∗ gcont l m (fv_lift v).
  Proof. iIntros (Hd) "Hbs". iApply gcont_of_c. by iApply gcont_c_of_bytes. Qed.

  Lemma gcont_lift_bytes l m v : gcont l m (fv_lift v) -∗ ∃ bs, l ↦b bs ∗ ⌜decode_value m bs = Some v⌝.
  Proof.
    iIntros "(%R & %fbs & Hfb & [%Hrep _] & _)". destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & Hd).
    rewrite gfbytes_bytes. iExists bs. by iFrame.
  Qed.

  (** ** The cells of separate contents agree *)

  (** A cell embedded in [fv] (at the structure of [m]) is registered at its erased type in
      [R]. *)
  Lemma gcells_cell_in R m fbs fv l g :
    frepr R m fbs fv → g ∈ fv_cells fv →
    gcells l m fv -∗ ∃ γ m' cs, ⌜R !! g = Some (m', cs)⌝ ∗ gcell_reg g γ m'.
  Proof.
    intros Hrep. revert l. induction Hrep as [m g' cs Hg'|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars dc sz al fbs t vm o tg d Hlen Hdc Ht0 Hvm Hd IH Hpad
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros l Hg.
    - apply elem_of_list_singleton in Hg as ->. iIntros "(%γ & Hreg & _)". iExists γ, (mty_erase m), cs.
      by iFrame.
    - rewrite fv_cells_lift in Hg. by apply not_elem_of_nil in Hg.
    - destruct (fv_cells_tuple_inv _ _ Hg) as (k & fvk & Hk & Hgk).
      destruct (fs !! k) as [[o fm]|] eqn:Hf; [|apply lookup_ge_None in Hf; apply lookup_lt_Some in Hk; lia].
      rewrite gcells_tuple. iIntros "H". iDestruct (big_sepL_lookup with "H") as "H"; [done|].
      rewrite Hf. iApply (IH k (o, fm) fvk Hf Hk (l +ₗ o) Hgk with "H").
    - rewrite gcells_enum Hvm. iIntros "H". iApply (IH (l +ₗ o) Hg with "H").
    - destruct (fv_cells_union_inv _ _ _ Hg) as (j & e & Hj & Hge).
      destruct (Forall2_lookup_l _ _ _ _ _ Hufs Hj) as ([o fm] & Hf & Hef).
      rewrite gcells_union. iIntros "H". iDestruct (big_sepL_lookup with "H") as "H"; [done|].
      rewrite Hef. iApply (IH j e (o, fm) Hj Hf (l +ₗ o) Hge with "H").
  Qed.

  Lemma gcell_reg_agree g γ γ' m m' : gcell_reg g γ m -∗ gcell_reg g γ' m' -∗ ⌜γ = γ' ∧ m = m'⌝.
  Proof. iIntros "[H1 _] [H2 _]". by iDestruct (ghost_map_elem_agree with "H1 H2") as %[= -> ->]. Qed.

  Lemma gcell_reg_elem g γ m : gcell_reg g γ m -∗ g ↪[gcells_name]□ (γ, m).
  Proof. by iIntros "[$ _]". Qed.

  Lemma gcell_reg_never g γ m : gcell_reg g γ m -∗ ⌜∀ a, m ≠ never_mty a⌝.
  Proof. by iIntros "[_ [$ _]]". Qed.

  Lemma gcell_reg_key g γ m : gcell_reg g γ m -∗ ⌜gmb_a_name γ = g⌝.
  Proof. by iIntros "[_ [_ [$ _]]]". Qed.

  (** A zero-sized registered type has a value of no bytes. *)
  Lemma gcell_reg_zst g γ m :
    mty_size m = 0 → gcell_reg g γ m -∗ ⌜∃ v, decode_value m [] = Some v⌝.
  Proof. iIntros (Hz) "[_ [_ [_ %H]]]". iPureIntro. by apply H. Qed.

  (** Two contents (separate or not) register their common cells at the same entry. *)
  Lemma gcells_agree R1 R2 m1 m2 fbs1 fbs2 fv1 fv2 l1 l2 :
    reg_wf R1 → reg_wf R2 → frepr R1 m1 fbs1 fv1 → frepr R2 m2 fbs2 fv2 →
    gcells l1 m1 fv1 -∗ gcells l2 m2 fv2 -∗
    ⌜∀ g, g ∈ fv_cells fv1 → g ∈ fv_cells fv2 → R1 !! g = R2 !! g⌝.
  Proof.
    iIntros (HR1 HR2 H1 H2) "C1 C2 %g %Hg1 %Hg2".
    iDestruct (gcells_cell_in with "C1") as (γ1 m1' cs1 HL1) "Hreg1"; [done..|].
    iDestruct (gcells_cell_in with "C2") as (γ2 m2' cs2 HL2) "Hreg2"; [done..|].
    iDestruct (gcell_reg_agree with "Hreg1 Hreg2") as %[_ <-].
    rewrite HL1 HL2. rewrite (proj1 (HR1 _ _ _ HL1)) (proj1 (HR2 _ _ _ HL2)). done.
  Qed.

  (** ** Contents of tuples and enums *)

  (** The representation depends only on the registry entries of the cells of the value. *)
  Lemma frepr_restrict R R' m fbs fv :
    frepr R m fbs fv → (∀ g, g ∈ fv_cells fv → R' !! g = R !! g) → frepr R' m fbs fv.
  Proof.
    induction 1 as [m g cs Hg|m bs v Hdec|fs sz al fbs fvs Hlen Hlenf Hfs IH Hpad
      |vars dc sz al fbs t vm o tg d Hlen Hdc Ht0 Hvm Hd IH Hpad Hrp
      |fs chs sz al fbs ces ufs Hlen Hnd Hufs Hdisj Hce Hfs IH Hpad]; intros HR'.
    - constructor. rewrite HR' //. by left.
    - by constructor.
    - constructor; [done|done| |done]. intros k f fv Hf Hfv. apply (IH k f fv Hf Hfv).
      intros g Hg. apply HR'. by eapply fv_cells_tuple.
    - econstructor; [done|done|done|done| |done|done]. by apply IH.
    - econstructor; [done..| |done]. intros j e f Hj Hf. apply (IH j e f Hj Hf).
      intros g Hg. apply HR'. by eapply fv_cells_union.
  Qed.

  (** A representation can be moved to a registry that also contains another registry
      [R2], in which the representations of values whose common cells have the same entries
      stay valid. *)
  Lemma frepr_union_l R1 R2 m1 fbs1 fv1 :
    frepr R1 m1 fbs1 fv1 → reg_wf R1 → reg_wf R2 →
    ∃ R, frepr R m1 fbs1 fv1 ∧ reg_wf R ∧
      ∀ m fbs fv, frepr R2 m fbs fv → (∀ g, g ∈ fv_cells fv1 → g ∈ fv_cells fv → R1 !! g = R2 !! g) →
        frepr R m fbs fv.
  Proof.
    intros H1 HR1 HR2.
    set R1' := filter (λ e : positive * (mty * list positive), e.1 ∈ fv_cells fv1) R1.
    exists (R1' ∪ R2). split_and!.
    - eapply frepr_restrict; [done|]. intros g Hg.
      destruct (R1 !! g) as [e|] eqn:He.
      + apply lookup_union_Some_l. by apply map_lookup_filter_Some.
      + rewrite lookup_union_r; [|by apply map_lookup_filter_None; left].
        destruct (frepr_cells_in _ _ _ _ _ H1 Hg) as (? & ? & HR & _). by rewrite He in HR.
    - intros g m cs [HL|[_ HL]]%lookup_union_Some_raw.
      + apply map_lookup_filter_Some in HL as [HL _]. by eapply HR1.
      + by eapply HR2.
    - intros m fbs fv H2 Hd. eapply frepr_restrict; [done|]. intros g Hg.
      destruct (decide (g ∈ fv_cells fv1)) as [Hg1|Hg1].
      + destruct (frepr_cells_in _ _ _ _ _ H1 Hg1) as (m' & cs & HR & _).
        rewrite (lookup_union_Some_l _ _ _ (m', cs)); [by rewrite -(Hd g Hg1 Hg) HR|].
        by apply map_lookup_filter_Some.
      + rewrite lookup_union_r //. apply map_lookup_filter_None. right. intros e _ Hin.
        by apply Hg1.
  Qed.

  (** The cells of contents agree with those of a list of contents. *)
  Lemma gcells_agree_list R1 R2 m1 fbs1 fv1 l1 l (ps : list ((nat * mty) * FValue)) :
    reg_wf R1 → reg_wf R2 →
    frepr R1 m1 fbs1 fv1 → (∀ k p, ps !! k = Some p → ∃ fbs, frepr R2 p.1.2 fbs p.2) →
    gcells l1 m1 fv1 -∗ ([∗ list] p ∈ ps, gcells (l +ₗ Z.of_nat p.1.1) p.1.2 p.2) -∗
    ⌜∀ k p g, ps !! k = Some p → g ∈ fv_cells fv1 → g ∈ fv_cells p.2 → R1 !! g = R2 !! g⌝.
  Proof.
    iIntros (HR1 HR2 H1 Hps) "C Cs". iInduction ps as [|p ps] "IH" forall (Hps).
    - iPureIntro. intros ???. by rewrite lookup_nil.
    - rewrite big_sepL_cons. iDestruct "Cs" as "[C' Cs]".
      destruct (Hps 0%nat p eq_refl) as [fbs Hp].
      iDestruct (gcells_agree R1 R2 with "C C'") as %Hd0; [done..|].
      iDestruct ("IH" with "[%] C Cs") as %Hd1.
      { intros k p' Hk. by apply (Hps (S k)). }
      iPureIntro. intros [|k] p' g Hk; simplify_eq/=; [apply Hd0|by apply (Hd1 k)].
  Qed.

  (** ** Zero-sized contents

  The contents of a zero-sized type have no bytes, and all their nested cells are
  zero-sized ([frepr_mcells_bound]): they are only registry facts, persistent and
  independent of the location. *)
  Lemma gcells_zst_pers R l m fbs fv :
    reg_wf R → frepr R m fbs fv → mty_size m = 0 →
    gcells l m fv -∗ □ ∀ l', gcells l' m fv.
  Proof.
    iIntros (HR Hrep Hz) "C". have Hb := frepr_mcells_bound _ _ _ _ HR Hrep.
    rewrite (frepr_length _ _ _ _ HR Hrep) Hz in Hb.
    rewrite gcells_mcells.
    iDestruct (big_sepL_impl _ (λ _ c, ∃ γ, gcell_reg c.1.2 γ (mty_erase c.2))%I with "C []") as "#H".
    { iIntros "!>" (k c _) "(%γ & #Hreg & _)". by iExists γ. }
    iIntros "!>" (l'). rewrite gcells_mcells. iApply (big_sepL_impl with "H").
    iIntros "!>" (k c Hk) "(%γ & Hreg)". iExists γ. iFrame "Hreg".
    have Hc := Forall_lookup_1 _ _ _ _ Hb Hk. simpl in Hc.
    rewrite gcell_mr_zst //. lia.
  Qed.

  Lemma gcont_c_zst_pers m l l' fv fbs :
    mty_size m = 0 → gcont_c m l fv fbs -∗ □ gcont_c m l' fv fbs.
  Proof.
    iIntros (Hz) "(%R & _ & [%Hrep %HR] & C)".
    iDestruct (gcells_zst_pers with "C") as "#Cp"; [done..|].
    have Hl := frepr_length _ _ _ _ HR Hrep. rewrite Hz in Hl.
    destruct fbs; [|done]. iIntros "!>". iExists R. iSplit; [by rewrite /gfbytes|]. iSplit; [done|].
    iApply "Cp".
  Qed.

  Lemma gcont_c_zst_thin_ptr m l l' fv fbs :
    mty_size m = 0 → gcont_c m l fv fbs -∗ gcont_c m l' fv fbs.
  Proof. iIntros (Hz) "C". by iDestruct (gcont_c_zst_pers _ _ l' with "C") as "#$". Qed.

  Lemma gcont_zst_thin_ptr m l l' fv :
    mty_size m = 0 → gcont l m fv -∗ gcont l' m fv.
  Proof.
    rewrite !gcont_c_ex. iIntros (Hz) "[%fbs C]". iExists fbs.
    by iApply (gcont_c_zst_thin_ptr with "C").
  Qed.

End gcells_defs.

(** ** Allocation of the registry *)
Lemma gcells_ctx_alloc `{!lrustGS Σ, !llft_logicGS Σ, !gcellsGpreS Σ} E :
  ⊢ |={E}=> ∃ _ : gcellsGS Σ, gcells_ctx.
Proof.
  iMod (ghost_map_alloc_empty (K:=positive) (V:=gmb_name * mty)) as (γr) "Auth".
  iMod (ghost_map_alloc_empty (K:=minirust.block) (V:=vtpin_key * gname)) as (γv) "VAuth".
  set (H := GCellsGS Σ _ _ γr _ _ γv).
  iMod (inv_alloc gcellsN E (@gcells_inv _ _ _ H) with "[Auth]") as "#GC".
  { iNext. iExists ∅. iFrame "Auth". by rewrite big_sepM_empty. }
  iMod (inv_alloc vtpinN E (@vtpin_inv _ _ H) with "[VAuth]") as "#VP".
  { iNext. iExists ∅. rewrite big_sepS_empty. iSplit; [|done]. iExists ∅. by iFrame "VAuth". }
  iModIntro. iExists H. by iFrame "GC VP".
Qed.
