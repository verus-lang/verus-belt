From lrust.typing Require Export type.
From lrust.lifetime Require Import lifetime_full guarded_bor.
From lrust.util Require Export proph_bor.
From guarding Require Import guard tactics.
From lrust.typing Require Import own bytes_layout.
From lrust.prophecy Require Import pbrel.
Set Default Proof Using "Type".
Implicit Type 𝔄 𝔅: syn_type.

(** * Encoding of depths

  The prophecy variable of a unique borrow ranges over the borrowed value
  together with its depth indices [(d, g)], encoded as positives. *)

Definition enc_depth (d: nat) : positive := Pos.of_succ_nat d.
Definition dec_depth (p: positive) : nat := Nat.pred (Pos.to_nat p).

Lemma dec_enc_depth d : dec_depth (enc_depth d) = d.
Proof. rewrite /dec_depth /enc_depth SuccNat2Pos.id_succ. done. Qed.

Global Instance enc_depth_inj : Inj (=) (=) enc_depth.
Proof. intros d d' Heq. by rewrite -(dec_enc_depth d) -(dec_enc_depth d') Heq. Qed.

(** The value of the prophecy variable of a unique borrow: the borrowed value, its
    fancy bytes, its depths, and the ghost name of the state of the borrow's pinned body
    (see [cpd_body]). The current value of the variable (that of its controller) has no
    bytes: the bytes of the referent are in the prophecy of the controller
    ([design_docs/byte-prophecies.md]). *)
Definition uniq_cell {𝔄} (x: ~~𝔄) (d g: nat) (γ: gname) : ~~ (uniq_cellₛ 𝔄) :=
  (x, ([], (enc_depth d, (enc_depth g, γ)))).

Definition cell_d {𝔄} (c: ~~ (uniq_cellₛ 𝔄)) : nat := dec_depth c.2.2.1.
Definition cell_g {𝔄} (c: ~~ (uniq_cellₛ 𝔄)) : nat := dec_depth c.2.2.2.1.
Definition cell_γ {𝔄} (c: ~~ (uniq_cellₛ 𝔄)) : gname := c.2.2.2.2.

Lemma cell_d_uniq_cell {𝔄} (x: ~~𝔄) d g γ : cell_d (uniq_cell x d g γ) = d.
Proof. by rewrite /cell_d /= dec_enc_depth. Qed.
Lemma cell_g_uniq_cell {𝔄} (x: ~~𝔄) d g γ : cell_g (uniq_cell x d g γ) = g.
Proof. by rewrite /cell_g /= dec_enc_depth. Qed.
Lemma cell_γ_uniq_cell {𝔄} (x: ~~𝔄) d g γ : cell_γ (uniq_cell x d g γ) = γ.
Proof. done. Qed.

Lemma uniq_prvar_app_irrel {𝔄} (x x': ~~𝔄) ξi (π: proph_asn) :
  (π (uniq_prvar x ξi)).1 = (π (uniq_prvar x' ξi)).1.
Proof.
  rewrite /uniq_prvar /uniq_cell_tyi.
  by rewrite (proof_irrel (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x inhabitant)))
                         (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x' inhabitant)))).
Qed.

Section uniq_util.
  Context `{!typeG Σ}.

  (** * Unique borrows

    A unique borrow [&uniq{κ} ty] at value [(l, x, ξi, d, g, idx)] is a generalized
    prophetic borrow ([proph_idx_bor_gen]) of the prophecy variable [ξ :=
    uniq_prvar x ξi] at lifetime [κ], with a _pinned, state-indexed_ body
    ([cpd_body]): the body is the interpretation of a fixed core ([OfTy ty], the
    leaf contents [leaf_contents κp ty]) at a state [(p, r)] (a blocking pattern and a
    refinement, see [lstate.v]) held in a Leibniz ghost variable [γ], whose name is
    stored in the value of [ξ] ([uniq_cell]); the controller prophecy of [ξ] is the
    denotation of [r]. The owner of the borrow
    holds the other half of the ghost variable, at the trivial state
    [lstate_triv x] ([PatLeaf], [PlaceIn x]); at that state, the body is exactly the
    (guarded, lazy) payload [uniq_payload] ([uniq_gbody_triv_open],
    [uniq_gbody_triv_close]), so that the operations on unique borrows are as for a
    plain prophetic borrow of the payload. Other states arise when the place behind
    the borrow is unfolded or blocked (see [ltype.v]; a leaf sees a state with a
    structured refinement, written by an unfolded place, as blocked at [κp]); the borrow can then be
    switched to another core (with a fresh ghost variable), and the old body is
    given a state that gives back the new contents once they are unblocked
    ([PatUniqBlocked], with a [PlaceProph] refinement).

    The ghost name [γ] and the lifetime [κp] of the membership condition [pat_ok]
    are existentially quantified in the ownership of the borrow; [κp] is the
    lifetime of the borrow when it was created (or switched), [κ ⊑ κp] (the borrow
    may have been shortened, e.g. by subtyping, which does not change the body).

    When [κ] has ended, the lender gets the controller and the body at some state
    ([uniq_lender]); with a guard for the lifetime of the type it can run the lazy
    update of the body, unblock it ([pat_ok]: all blocked lifetimes are included in
    [κp]) and compose the controller's equalizer with the refinement
    ([proph_ctrl_eqz_compose]).

    ** The payload

    The payload is lazy: the time receipt and the ownership predicate of the contents
    are under a guarded update ([guarded_upd]) with the mask [lazyE], for the lifetime
    [ty_lft ty] of the referent type. The bytes of the contents are outside the guarded
    update (see [design_docs/guarded-mutable-borrows-plan.md]):
    in every state of the body, they can be forced with the mask [lazyB] and dead tokens
    only ([leaf_contents_unblock]), without a guard for the lifetime of the type. The update can fire
    inheritances of the lifetime logic ([[†κ] ={↑Nllft}=∗ …]) and open borrows, which
    cannot be done in the closing view shift of a borrow (whose mask is
    [↑NllftUsr ∪ ↑NllftUsr2]). Since [↑NllftG ⊆ ↑Nllft ⊆ lazyE], it can never run
    while a guard is open.

    Running the update needs a guard for [ty_lft ty]. An opener of the borrow (at
    [κ]) has a guard for [κ], and [κ ⊑ ty_lft ty] from the ownership predicate of
    [&uniq]; it opens the borrow with half of the guard and runs the update with the
    other half, paying for the later in front of the contents with a later credit or
    a program step. A lender gets a guard when it unblocks: the blocked leaves of
    the places hold a pending ownership ([uniq_blocked_owned]) that is settled with
    a guard for the lifetime of the type. The masks [lazyE] and [lazyB] are defined in
    [gcont.v]. *)

  (** ** Place refinements *)

  (** The relation between a place refinement and a value. *)
  Definition place_rfn_rel {𝔄} (r: place_rfn 𝔄) (x: ~~𝔄) : iProp Σ :=
    match r with
    | PlaceIn x' => ⌜x = x'⌝
    | PlaceProph _ f _ => ▷ (f :== vπ x)
    end.

  (** The relation gives an equalizer of the denotation (under a later). *)
  Lemma place_rfn_rel_eqz {𝔄} (r: place_rfn 𝔄) x :
    place_rfn_rel r x -∗ ▷ (place_rfn_den r :== vπ x).
  Proof.
    destruct r as [x'|x₀ f]; simpl; [|by iIntros "$"].
    iIntros (->) "!>". iApply proph_eqz_refl.
  Qed.

  (** ** The membership condition

    The pinned body of a borrow with pattern lifetime [κ] only admits patterns whose
    blocked lifetimes are included in [κ], so that they end when [κ] ends. The
    inclusion is semantic: the unblocking always happens in a lazy update (mask
    [lazyE ⊇ ↑NllftG], see [pat_ok_dead]), and a semantic inclusion survives
    shortening the lifetime of the borrow. *)
  Definition pat_ok (κ: lft) (p: lpat) : iProp Σ := [∗ list] α ∈ pat_blk_lfts p, α ⊑ κ.
  Global Instance pat_ok_persistent κ p : Persistent (pat_ok κ p) := _.

  Lemma pat_ok_leaf κ : ⊢ pat_ok κ PatLeaf.
  Proof. by rewrite /pat_ok /=. Qed.

  Lemma pat_ok_uniq_blocked κ α : α ⊑ κ -∗ pat_ok κ (PatUniqBlocked α).
  Proof. rewrite /pat_ok /=. iIntros "$". Qed.


  Lemma pat_ok_dead κ p E :
    ↑NllftG ⊆ E →
    llft_ctx -∗ pat_ok κ p -∗ [†κ] ={E}=∗ [∗ list] α ∈ pat_blk_lfts p, [†α].
  Proof.
    iIntros (?) "#LFT #Ok #†κ". rewrite /pat_ok.
    iInduction (pat_blk_lfts p) as [|α αl] "IH"; simpl; [done|].
    iDestruct "Ok" as "[Hα Ok]". iMod ("IH" with "Ok") as "$".
    iApply (llftl_incl_dead_implies_dead with "LFT Hα †κ"). done.
  Qed.

  Definition uniq_tokγ {𝔄} (x: ~~ 𝔄) (ξi: positive) (d g: nat) (idx: Idx) (γ: gname)
      : iProp Σ :=
    ghost_var γ (1/2) (lstate_triv x) ∗ proph_bor_tok (uniq_prvar x ξi) (uniq_cell x d g γ) idx.

  Definition uniq_pat_lft (κ κp: lft) : iProp Σ := κ ⊑ κp.
  Global Instance uniq_pat_lft_persistent κ κp : Persistent (uniq_pat_lft κ κp) := _.

  Global Instance uniq_tokγ_timeless {𝔄} (x: ~~ 𝔄) ξi d g idx γ :
    Timeless (uniq_tokγ x ξi d g idx γ).
  Proof. apply _. Qed.

  (** ** Resolution *)

End uniq_util.
Global Typeclasses Opaque uniq_pat_lft.

(** The components of the value of a unique borrow. *)
Section uniq_bor_val_parts.
  Definition uniq_bor_thin_ptr {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : thin_ptr :=
      match m with (l, x0, ξi, d', g', idx) => l end.
  
  Definition uniq_bor_current {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : ~~ 𝔄 :=
      match m with (l, x0, ξi, d', g', idx) => x0 end.
      
  Definition uniq_bor_future {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (π : proph_asn) : 𝔄 := (vπ m π).2.
      
  Definition uniq_bor_ξi {𝔄} (m: ~~ (uniq_borₛ 𝔄)) : positive :=
      match m with (l, x0, ξi, d', g', idx) => ξi end.

  (** The final fancy bytes of the referent of a unique borrow: the byte component of its
      prophecy variable ([design_docs/byte-prophecies.md]). *)
  Definition uniq_bor_fbytes {𝔄} (m: ~~ (uniq_borₛ 𝔄)) (π : proph_asn) : list fbyte :=
      (π (uniq_prvar (uniq_bor_current m) (uniq_bor_ξi m))).2.1.
End uniq_bor_val_parts.

(** * Unique borrows of bytes

The leaves own bytes: the points-to of a leaf [OfTy ty] at [l] with value [x] is
[cbytes ty x l] (bytes at [l] that represent [x], [bytes_own]: fancy bytes, which may
contain cells). The generic parts above (the encoding of depths, [uniq_cell], [lazyE],
[place_rfn_rel], [pat_ok], [cpd_body], [uniq_tokγ], [uniq_pat_lft]) do
not depend on the bytes. *)

Section uniq_util_bytes.
  Context `{!typeG Σ}.

  (** The bytes at the location [l] represent [x]. *)
  Definition cbytes {𝔄} (ty: type 𝔄) (x: ~~𝔄) (l: thin_ptr) : iProp Σ := bytes_own ty l x.

  Global Instance cbytes_timeless {𝔄} (ty: type 𝔄) x l : Timeless (cbytes ty x l).
  Proof. apply _. Qed.

  (** A type with place bytes is sized ([bytes_own_unsized]). *)
  Lemma cbytes_sized {𝔄} (ty: type 𝔄) x l : cbytes ty x l -∗ ⌜syn_sized 𝔄⌝.
  Proof.
    iIntros "B". destruct (decide (syn_sized 𝔄)) as [|Hs]; [done|].
    by iDestruct (bytes_own_unsized with "B") as %[].
  Qed.

  (** The bytes of the root of a unique borrow (its payload, [uniq_payload], and the
      leaf of its body, [leaf_contents]) are at the value-dependent MiniRust type
      ([vbytes_own]: the array of the elements, for a slice; see
      [design_docs/layout-meta-and-slices.md], §8.9). The leaves of places keep the static
      [cbytes]. For a sized type the two coincide ([rbytes_sized]), and the bytes of a place
      are always root bytes (no bytes represent a value of an unsized type at its static
      MiniRust type). *)
  Definition rbytes {𝔄} (ty: type 𝔄) (x: ~~𝔄) (l: thin_ptr) : iProp Σ := vbytes_own ty l x.

  Global Instance rbytes_timeless {𝔄} (ty: type 𝔄) x l : Timeless (rbytes ty x l).
  Proof. apply _. Qed.

  Lemma rbytes_sized {𝔄} `{!Sized 𝔄} (ty: type 𝔄) x l : rbytes ty x l ⊣⊢ cbytes ty x l.
  Proof. apply vbytes_own_sized. Qed.

  (** The bytes of a pointer, at a location aligned to pointers. *)
  Definition ptr_cell (l: thin_ptr) (l': thin_ptr) : iProp Σ :=
    ∃ bs, l ↦b bs ∗ ⌜ptr_bytes l' bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.

  Global Instance ptr_cell_timeless l l' : Timeless (ptr_cell l l').
  Proof. apply _. Qed.

  Lemma ty_align_ptr {𝔄} (ty: type (at_thin_ptrₛ 𝔄)) : ty_align ty = PTR_ALIGN.
  Proof. rewrite ty_align_eq /syn_align /=. by destruct (syn_kind 𝔄). Qed.
  Lemma ty_align_uniq_bor {𝔄} (ty: type (uniq_borₛ 𝔄)) : ty_align ty = PTR_ALIGN.
  Proof. rewrite ty_align_eq /syn_align /=. by destruct (syn_kind 𝔄). Qed.

  (** The bytes of a pointer to [l'] of metadata [pm] ([ptr_vbytes]: a fat pointer for a
      slice), at a location aligned to pointers: the cell of a pointer node to a referent of
      metadata [pm] ([uniq_node]). For [PMThin] it is [ptr_cell]. *)
  Definition ptr_vcell (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) : iProp Σ :=
    ∃ bs, l ↦b bs ∗ ⌜ptr_vbytes l' pm bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.

  Global Instance ptr_vcell_timeless l l' pm : Timeless (ptr_vcell l l' pm).
  Proof. apply _. Qed.

  Lemma ptr_vcell_aligned l l' pm : ptr_vcell l l' pm -∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.
  Proof. by iIntros "(%bs & _ & _ & $)". Qed.

  Lemma ty_vvalid_pm_valid {𝔄} (ty: type 𝔄) l x : ty_vvalid ty l x → pm_valid (syn_pmeta x).
  Proof.
    rewrite /ty_vvalid. destruct (syn_sized 𝔄) eqn:Hs; [|by intros [??]].
    intros _. by rewrite syn_pmeta_sized ?Hs.
  Qed.

  Lemma ty_vvalid_ptr_valid {𝔄} (ty: type 𝔄) l x : ty_vvalid ty l x → ptr_valid l.
  Proof. intros H. by eapply ptr_valid_range_valid, ty_vvalid_range. Qed.

  Lemma mty_align_ptr_mty k : mty_align (ptr_mty k) = PTR_ALIGN.
  Proof. by destruct k. Qed.

  Lemma cbytes_at_thin_ptr_gen {𝔄} (ty: type (at_thin_ptrₛ 𝔄)) x l :
    cbytes ty x l ⊣⊢ ptr_vcell l x.1 (syn_pmeta x.2).
  Proof.
    rewrite /cbytes /ptr_vcell. iSplit.
    - iIntros "B". iDestruct (bytes_own_aligned with "B") as %Hal.
      rewrite ty_align_ptr in Hal. rewrite bytes_own_nocell; [|by rewrite ty_align_ptr]. iDestruct "B" as (bs) "[Hbs %Hb]".
      rewrite ty_bytes_syn syn_bytes_at_thin_ptr_gen in Hb. iExists bs. by iFrame.
    - iIntros "(%bs & Hbs & %Hb & %Hal)". rewrite bytes_own_nocell; [|by rewrite ty_align_ptr].
      iExists bs. iFrame. by rewrite ty_bytes_syn syn_bytes_at_thin_ptr_gen.
  Qed.

  (** The same for a box (whose bytes are those of the pointer to its pointee). *)
  Lemma ty_align_box {𝔄} (ty: type (boxₛ 𝔄)) : ty_align ty = PTR_ALIGN.
  Proof. rewrite ty_align_eq /syn_align /=. by destruct (syn_kind 𝔄). Qed.

  (** A pointer cell of metadata [pm] with the bytes [bs], and a guard of it. *)
  Definition ptr_vcell_at (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) (bs: list abyte) : iProp Σ :=
    l ↦b bs ∗ ⌜ptr_vbytes l' pm bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.

  Definition ptr_vgrd (G: iProp Σ) (n: nat) (l: thin_ptr) (l': thin_ptr) (pm: ptr_meta) : iProp Σ :=
    ∃ bs, G &&{↑NllftG; n}&&> ptr_vcell_at l l' pm bs.

  Global Instance ptr_vgrd_persistent G n l l' pm : Persistent (ptr_vgrd G n l l' pm).
  Proof. apply _. Qed.

  Lemma ptr_vgrd_trans_r G G' n l l' pm :
    (G' &&{↑NllftG}&&> G) -∗ ptr_vgrd G n l l' pm -∗ ptr_vgrd G' n l l' pm.
  Proof.
    iIntros "#G' (%bs & #G)". iExists bs. iApply (guards_transitive_right with "G' G").
  Qed.

  Lemma ptr_vgrd_later_mono G n n' l l' pm : n ≤ n' → ptr_vgrd G n l l' pm -∗ ptr_vgrd G n' l l' pm.
  Proof.
    iIntros (?) "(%bs & #G)". iExists bs. by iApply (lguards_weaken_later with "G").
  Qed.

  (** A pointer cell with the bytes [bs] (fixed, below a shared reference). *)
  Definition ptr_cell_at (l: thin_ptr) (l': thin_ptr) (bs: list abyte) : iProp Σ :=
    l ↦b bs ∗ ⌜ptr_bytes l' bs⌝ ∗ ⌜thin_ptr_aligned l PTR_ALIGN⌝.

  (** A guard of a pointer cell, with its bytes fixed outside the guard. *)
  Definition ptr_grd (G: iProp Σ) (n: nat) (l: thin_ptr) (l': thin_ptr) : iProp Σ :=
    ∃ bs, G &&{↑NllftG; n}&&> ptr_cell_at l l' bs.

  Global Instance ptr_grd_persistent G n l l' : Persistent (ptr_grd G n l l').
  Proof. apply _. Qed.

  Lemma ptr_grd_later_mono G n n' l l' : n ≤ n' → ptr_grd G n l l' -∗ ptr_grd G n' l l'.
  Proof.
    iIntros (?) "(%bs & #G)". iExists bs. by iApply (lguards_weaken_later with "G").
  Qed.

  (** The guards of the bytes of pointers of any metadata. *)
  Lemma bytes_grd_at_thin_ptr_gen {𝔄} G n (ty: type (at_thin_ptrₛ 𝔄)) x l :
    ptr_valid x.1 → pm_valid (syn_pmeta x.2) →
    bytes_grd G (↑NllftG) n ty l x -∗ ptr_vgrd G n l x.1 (syn_pmeta x.2).
  Proof.
    iIntros (??) "Pt".
    iDestruct (bytes_grd_view _ _ _ _ _ _ (ptr_value x.1 (syn_pmeta x.2)) with "Pt") as (bs) "#G".
    { rewrite -ty_val_eq. by apply syn_val_at_thin_ptr_gen. }
    iExists bs. iApply (guards_weaken_rhs_wand with "G"). iIntros "!> [Hbs [%Hb %Hal]]".
    have Hb' := Hb. rewrite ty_bytes_syn syn_bytes_at_thin_ptr_gen in Hb'. rewrite ty_align_ptr in Hal.
    iFrame "Hbs". iSplit; [done|]. iIntros "(Hbs & _ & _)". iFrame. by rewrite ty_align_ptr.
  Qed.

  Lemma bytes_grd_box_gen {𝔄} G n (ty: type (boxₛ 𝔄)) x l :
    ptr_valid x.1.1 → pm_valid (syn_pmeta x.2) →
    bytes_grd G (↑NllftG) n ty l x -∗ ptr_vgrd G n l x.1.1 (syn_pmeta x.2).
  Proof.
    iIntros (??) "Pt".
    iDestruct (bytes_grd_view _ _ _ _ _ _ (ptr_value x.1.1 (syn_pmeta x.2)) with "Pt") as (bs) "#G".
    { rewrite -ty_val_eq. by apply (syn_val_at_thin_ptr_gen (bx_lv x)). }
    iExists bs. iApply (guards_weaken_rhs_wand with "G"). iIntros "!> [Hbs [%Hb %Hal]]".
    have Hb' := Hb. rewrite ty_bytes_syn syn_bytes_box_gen in Hb'. rewrite ty_align_box in Hal.
    iFrame "Hbs". iSplit; [done|]. iIntros "(Hbs & _ & _)". iFrame. by rewrite ty_align_box.
  Qed.

  Lemma bytes_grd_uniq_bor_gen {𝔄} G n (ty: type (uniq_borₛ 𝔄)) l' x ξi d g idx l :
    ptr_valid l' → pm_valid (syn_pmeta x) →
    bytes_grd G (↑NllftG) n ty l (l', x, ξi, d, g, idx) -∗ ptr_vgrd G n l l' (syn_pmeta x).
  Proof.
    iIntros (??) "Pt".
    iDestruct (bytes_grd_view _ _ _ _ _ _ (ptr_value l' (syn_pmeta x)) with "Pt") as (bs) "#G".
    { rewrite -ty_val_eq. by apply syn_val_uniq_bor_gen. }
    iExists bs. iApply (guards_weaken_rhs_wand with "G"). iIntros "!> [Hbs [%Hb %Hal]]".
    have Hb' := Hb. rewrite ty_bytes_syn syn_bytes_uniq_bor_gen in Hb'. rewrite ty_align_uniq_bor in Hal.
    iFrame "Hbs". iSplit; [done|]. iIntros "(Hbs & _ & _)". iFrame. by rewrite ty_align_uniq_bor.
  Qed.

  (** ** Fancy bytes at a fancy value

    In the bodies of unique borrows, the bytes of the leaves are kept outside the guarded
    update of their ghost ownership (see
    [design_docs/guarded-mutable-borrows-plan.md]), quantified over the fancy value that
    they represent: [fbytes ty l fv] are the bytes at [l] of some value of [ty] whose fancy
    value is [fv]. The ghost ownership is then that of a value of fancy value [fv]
    ([ofty_gho]). Since the bytes only depend on the fancy value, the two
    parts can be put back together. The bytes can be forced with the mask
    [lazyB] and dead tokens, without a guard for the lifetime of the type
    ([leaf_contents_unblock]). *)
  Definition fbytes {𝔄} (ty: type 𝔄) (l: thin_ptr) (fv: FValue) : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ cbytes ty x l.

  Global Instance fbytes_timeless {𝔄} (ty: type 𝔄) l fv : Timeless (fbytes ty l fv).
  Proof. apply _. Qed.

  (** The refinement [lr] admits the fancy value [fv]: a value [PlaceIn x] must have the
      fancy value [fv]. *)
  Definition lr_fval {𝔄} (ty: type 𝔄) (lr: place_rfn 𝔄) (fv: FValue) : Prop :=
    match lr with PlaceIn x => ty.(ty_fval) x = Some fv | PlaceProph _ _ _ => True end.

  (** The root bytes at a fancy value, as [fbytes]. *)
  Definition rfbytes {𝔄} (ty: type 𝔄) (pm: ptr_meta) (l: thin_ptr) (fv: FValue) : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜syn_pmeta x = pm⌝ ∗ rbytes ty x l.

  Global Instance rfbytes_timeless {𝔄} (ty: type 𝔄) pm l fv : Timeless (rfbytes ty pm l fv).
  Proof. apply _. Qed.

  Lemma rbytes_fval {𝔄} (ty: type 𝔄) x x' l :
    ty.(ty_fval) x = ty.(ty_fval) x' → rbytes ty x l ⊣⊢ rbytes ty x' l.
  Proof. apply vbytes_own_fval. Qed.

  Lemma rfbytes_rbytes {𝔄} (ty: type 𝔄) pm x l fv :
    ty.(ty_fval) x = Some fv → rfbytes ty pm l fv -∗ rbytes ty x l.
  Proof.
    iIntros (Hx) "(%x0 & %Hx0 & _ & B)". rewrite (rbytes_fval ty x x0) //. by rewrite Hx Hx0.
  Qed.

  (** ** Exact fancy bytes ([design_docs/byte-prophecies.md], §5.2)

      [fbytes_at ty l fv fbs] and [rfbytes_at ty pm l fv fbs] are [fbytes] and [rfbytes] at
      the fancy bytes [fbs] ([bytes_frz], [vbytes_frz]). The fancy bytes of the bytes of a
      value are related to its prophetic value. *)
  Definition fbytes_at {𝔄} (ty: type 𝔄) (l: thin_ptr) (fv: FValue) (fbs: list fbyte) : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ bytes_frz ty l x fbs.
  Definition rfbytes_at {𝔄} (ty: type 𝔄) (pm: ptr_meta) (l: thin_ptr) (fv: FValue) (fbs: list fbyte)
      : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ ⌜syn_pmeta x = pm⌝ ∗ vbytes_frz ty l x fbs.

  Global Instance fbytes_at_timeless {𝔄} (ty: type 𝔄) l fv fbs : Timeless (fbytes_at ty l fv fbs).
  Proof. apply _. Qed.
  Global Instance rfbytes_at_timeless {𝔄} (ty: type 𝔄) pm l fv fbs :
    Timeless (rfbytes_at ty pm l fv fbs).
  Proof. apply _. Qed.

  (** The frozen bytes of a value are related to its prophetic value. *)
  Lemma bytes_frz_pbrel {𝔄} (ty: type 𝔄) l x fbs : bytes_frz ty l x fbs -∗ ⌜∀ π, pbrel (vπ x π) fbs⌝.
  Proof.
    iIntros "(_ & %R & %fv & _ & [%Hb [%HR _]] & _)". iPureIntro. intros π.
    apply (pbrel_fbytes R); [done|]. exact (proj1 (ty_fbytes_syn ty R x fbs) Hb).
  Qed.

  (** The byte witness of a moved-out leaf ([moved_wit] of [ltype.v]): the fancy bytes of the
      moved value. *)
  Lemma cbytes_moved_wit {𝔄} (ty: type 𝔄) x l : cbytes ty x l ⊢ ⌜∃ fbs, ∀ π, pbrel (vπ x π) fbs⌝.
  Proof.
    rewrite /cbytes bytes_own_frz. iIntros "[%fbs B]". iDestruct (bytes_frz_pbrel with "B") as %H.
    iPureIntro. by exists fbs.
  Qed.

  Lemma vbytes_frz_pbrel {𝔄} (ty: type 𝔄) l x fbs : vbytes_frz ty l x fbs -∗ ⌜∀ π, pbrel (vπ x π) fbs⌝.
  Proof.
    iIntros "(_ & %R & %fv & _ & [(_ & %fv' & %Hfv' & %Hr) [%HR _]] & _)". iPureIntro. intros π.
    apply (pbrel_repr R x fv'); [done|by rewrite (ty_fval_eq ty)|by rewrite (ty_vmty_eq ty)].
  Qed.

  (** ** Leaves in [Owned] mode

    A leaf [OfTy ty] contains a value: its points-to and its ownership predicate
    (under [m] laters, one per enclosing owned pointer). A blocked leaf holds an
    inheritance that gives back pending ownership of the leaf (to be settled with a
    guard for the lifetime of the type);
    the inheritance can be fired with the mask [lazyB] and gives back the bytes at once
    and the ghost ownership in a lazy update.

    The time receipt of the contents given back by a blocked leaf under [m] owned
    pointers is shifted by [m] ([⧖((m + S d') `max` g')]), so that the owned pointers
    above it can be folded back at depths increased by one per pointer. For [m = 0], this is the usual
    receipt [⧖(S d' `max` g')]. *)
  Definition ofty_owned {𝔄} (m: nat) (ty: type 𝔄) (x: ~~𝔄) (d g: nat)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    cbytes ty x l ∗ ▷^m ty.(ty_gho_own) x d g tid.

  (** The ghost part of a leaf of fancy value [fv]. *)
  Definition ofty_gho {𝔄} (m: nat) (ty: type 𝔄) (lr: place_rfn 𝔄) (fv: FValue) (d g: nat)
      (tid: thread_id) : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ place_rfn_rel lr x ∗ ▷^m ty.(ty_gho_own) x d g tid.

  (** *** Byte states ([design_docs/byte-prophecies.md], §5)

    The body of a unique borrow keeps the fancy bytes of its contents as the bytes
    component of its controller (the _byte state_ [bπ]). An unblocked leaf owns exact bytes
    ([rfbytes_at]), a constant byte state. A blocked leaf has any byte state, related to the
    denotation of its refinement ([pbrel]), and its inheritance gives back exact bytes [fbs]
    with the _joint_ equalizer [place_rfn_brel] of the denotation and the byte state with
    the value and [fbs]. (The two cannot be separate: the byte state of a reborrow is the
    bytes component of its variable, which is resolved together with the value.) *)
  Definition place_rfn_brel {𝔄} (lr: place_rfn 𝔄) (bπ: proph (list fbyte)) (x: ~~𝔄)
      (fbs: list fbyte) : iProp Σ :=
    match lr with
    | PlaceIn x' => ⌜x = x'⌝ ∗ ▷ (bπ :== λ _, fbs)
    | PlaceProph _ f _ => ▷ ((λ π, (f π, bπ π)) :== (λ π, (vπ x π, fbs)))
    end.

  Lemma place_rfn_brel_rel {𝔄} (lr: place_rfn 𝔄) bπ x fbs :
    place_rfn_brel lr bπ x fbs -∗ place_rfn_rel lr x.
  Proof.
    destruct lr as [x'|x₀ f]; simpl; [by iIntros "[$ _]"|]. iIntros "Eqz !>".
    iApply (proph_eqz_fst_const with "Eqz").
  Qed.

  (** Related bytes have the size of a value of the same metadata. *)
  Lemma pbrel_vbsize {𝔄: syn_type} (v: 𝔄) fbs (x: ~~𝔄) :
    sem_pmeta v = syn_pmeta x → pbrel v fbs → length fbs = syn_vbsize x.
  Proof.
    intros Hm Hr. destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    { rewrite syn_vbsize_sized //. by eapply pbrel_slength. }
    destruct (syn_unsized _ Hs) as [[𝔅 ->]|[[lm ->]|[(L & 𝔄l & ->)|[[lm ->]|[𝔐 ->]]]]].
    - destruct Hr as [Hl _]. rewrite Hl /=. simpl in Hm. injection Hm as ->. done.
    - destruct Hr as (cs & -> & Hl). rewrite length_fmap Hl /syn_vbsize /syn_vmty /=. simpl in Hm. by rewrite Hm.
    - cbn [pbrel] in Hr. rewrite /syn_vbsize /syn_vmty -Hm.
      destruct (lm_vmty _ _); try done. by destruct Hr as [-> _].
    - destruct Hr as (bs & -> & Hl). rewrite length_fmap Hl /syn_vbsize /syn_vmty /=. simpl in Hm. by rewrite Hm.
    - simpl in Hm. injection Hm as _ Hm. rewrite Hr /syn_vbsize /syn_vmty /= Hm. done.
  Qed.

  (** The joint equalizer of a reborrow's prophecy variable, at its normalized byte
      prophecy ([PlaceGhostB]): the final bytes have the size of the value. *)
  Lemma place_ghost_brel_eqz {𝔄} (x₀: ~~𝔄) ξi x fbs :
    length fbs = syn_vbsize x₀ →
    (λ π, ((π (uniq_prvar x₀ ξi)).1, (π (uniq_prvar x₀ ξi)).2.1)) :== (λ π, (vπ x π, fbs)) -∗
    (λ π, (place_rfn_den (PlaceGhost x₀ ξi) π, PlaceGhostB x₀ ξi π)) :== (λ π, (vπ x π, fbs)).
  Proof.
    intros Hl. apply (proph_eqz_combine1 _ _ _ _ id); [done|]. intros π [= H1 H2].
    by rewrite /= /PlaceGhostB H1 H2 fit_length.
  Qed.

  Lemma place_rfn_brel_eqz {𝔄} (lr: place_rfn 𝔄) bπ x fbs :
    place_rfn_brel lr bπ x fbs -∗
    ▷ ((λ π, (place_rfn_den lr π, bπ π)) :== (λ π, (vπ x π, fbs))).
  Proof.
    destruct lr as [x'|x₀ f]; simpl; [|by iIntros "$"]. iIntros "[-> Eqz] !>".
    iApply (proph_eqz_pair with "[] Eqz"). iApply proph_eqz_refl.
  Qed.

  (** The relation of an unblocked leaf, at its constant byte state. *)
  Lemma place_rfn_rel_brel {𝔄} (lr: place_rfn 𝔄) x fbs :
    place_rfn_rel lr x -∗ place_rfn_brel lr (λ _, fbs) x fbs.
  Proof.
    destruct lr as [x'|x₀ f]; simpl.
    - iIntros (->). iSplit; [done|]. iIntros "!>". iApply proph_eqz_refl.
    - iIntros "Eqz !>". iApply (proph_eqz_pair with "Eqz []"). iApply proph_eqz_refl.
  Qed.

  (** The ghost part of a blocked leaf, given back by its inheritance, with the joint
      equalizer. *)
  Definition ofty_gho_b {𝔄} (m: nat) (ty: type 𝔄) (lr: place_rfn 𝔄) (bπ: proph (list fbyte))
      (fv: FValue) (fbs: list fbyte) (d g: nat) (tid: thread_id) : iProp Σ :=
    ∃ x, ⌜ty.(ty_fval) x = Some fv⌝ ∗ place_rfn_brel lr bπ x fbs ∗ ▷^m ty.(ty_gho_own) x d g tid.

  Lemma ofty_gho_b_gho {𝔄} m (ty: type 𝔄) lr bπ fv fbs d g tid :
    ofty_gho_b m ty lr bπ fv fbs d g tid -∗ ofty_gho m ty lr fv d g tid.
  Proof.
    iIntros "(%x & % & R & G)". iExists x. iFrame "G". iSplit; [done|].
    by iApply place_rfn_brel_rel.
  Qed.

  Lemma ofty_gho_gho_b {𝔄} m (ty: type 𝔄) lr fv fbs d g tid :
    ofty_gho m ty lr fv d g tid -∗ ofty_gho_b m ty lr (λ _, fbs) fv fbs d g tid.
  Proof.
    iIntros "(%x & % & R & G)". iExists x. iFrame "G". iSplit; [done|].
    by iApply place_rfn_rel_brel.
  Qed.

  Definition uniq_blocked_owned_b {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (bπ: proph (list fbyte)) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩ ∗ ⌜place_rfn_bdep lr bπ ∧ syn_sized 𝔄⌝ ∗
    ⌜∀ π, length (bπ π) = syn_bsize 𝔄⌝ ∗ ⌜place_rfn_bpin lr bπ⌝ ∗
    ([†α] ={lazyB}=∗ ∃ fv fbs, fbytes_at ty l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
      (∃ d' g', ⧖((m + S d') `max` g') ∗ ofty_gho_b m ty lr bπ fv fbs d' g' tid)).

  (** A blocked leaf of a place type ([typing/ltype.v]): a blocked leaf at some byte
      state. *)
  Definition uniq_blocked_owned {𝔄} (m: nat) (ty: type 𝔄) (α: lft) (lr: place_rfn 𝔄)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ bπ, uniq_blocked_owned_b m ty α lr bπ tid l.

  (** A blocked leaf from which nothing was lent ([design_docs/slice-unfold-design.md], §3.1),
      at its current value: its inheritance gives back the contents of the unblocked leaf, at
      their depths. *)
  Lemma uniq_blocked_owned_b_intro {𝔄} `{!Sized 𝔄} m (ty: type 𝔄) α x fbs d g tid l :
    ⧖((m + S d) `max` g) -∗ bytes_frz ty l x fbs -∗ ▷^m ty.(ty_gho_own) x d g tid -∗
    uniq_blocked_owned_b m ty α (PlaceIn x) (λ _, fbs) tid l.
  Proof.
    iIntros "#⧖ B G". iDestruct (bytes_frz_pbrel with "B") as %Hpb.
    iSplit; [by iApply proph_obs_true|]. iSplit.
    { iPureIntro. split; [intros ? _; by apply (proph_dep_const_fun _ fbs)|by apply sized]. }
    iDestruct "B" as "[%Hal (%R & %fv & Pt & %Hb & C)]". destruct Hb as (Hfb & HR & Hfv).
    iSplit; [iPureIntro=> _; by rewrite -(ty_bsize_eq ty) (proj1 Hfb)|]. iSplit; [done|].
    iIntros "_ !>". iExists fv, fbs. iSplitL "Pt C".
    { iExists x. iSplit; [done|]. iSplit; [done|]. iExists R, fv. by iFrame. }
    iApply guarded_upd_intro. iIntros "!>". iExists d, g. iFrame "⧖". iExists x. iFrame "G".
    iSplit; [done|]. iSplit; [done|]. iIntros "!>". iApply proph_eqz_refl.
  Qed.

  (** [c] selects the core interpretation, in which blocked leaves are unblocked. *)
  Definition leaf_owned {𝔄} (c: bool) (m: nat) (ty: type 𝔄) (p: lpat) (r: prfn 𝔄)
      (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match r with
    | inr _ => False
    | inl lr =>
        match p with
        | PatUniqBlocked α =>
            if c then ∃ x, place_rfn_rel lr x ∗ ofty_owned m ty x d g tid l
            else uniq_blocked_owned m ty α lr tid l
        | _ => ∃ x, place_rfn_rel lr x ∗ ofty_owned m ty x d g tid l
        end
    end%I.

  (** The bytes part of the root leaf of the body of a unique borrow, at the byte state
      [bπ]: as the bytes of a leaf of a place (at [m = 0]), with root bytes ([rfbytes_at]); a blocked root
      ([uniq_blocked_root]) gives back root bytes. (Unlike a blocked leaf of a place,
      [uniq_blocked_owned_b], it does not record the dependencies of its byte state: at a structured
      refinement the leaf is the view of a compound place, whose body records them,
      [cpd_body].) *)
  Definition uniq_blocked_root {𝔄} (ty: type 𝔄) (pm: ptr_meta) (α: lft) (lr: place_rfn 𝔄)
      (bπ: proph (list fbyte)) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ⟨π, pbrel (place_rfn_den lr π) (bπ π)⟩ ∗
    ([†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at ty pm l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
      (∃ d' g', ⧖(S d' `max` g') ∗ ofty_gho_b 0 ty lr bπ fv fbs d' g' tid)).

  Definition leaf_root_b {𝔄} (ty: type 𝔄) (pm: ptr_meta) (p: lpat) (lr: place_rfn 𝔄) (fv: FValue)
      (bπ: proph (list fbyte)) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    match p with
    | PatUniqBlocked α => uniq_blocked_root ty pm α lr bπ tid l
    | _ => (∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗ rfbytes_at ty pm l fv fbs) ∗ ⌜lr_fval ty lr fv⌝
    end%I.

  (** A blocked root from contents that are already unblocked, with exact bytes. *)
  Lemma uniq_blocked_root_intro {𝔄} (ty: type 𝔄) pm α lr fbs tid l :
    ⟨π, pbrel (place_rfn_den lr π) fbs⟩ -∗
    (∃ fv, rfbytes_at ty pm l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
      (∃ d' g', ⧖(S d' `max` g') ∗ ofty_gho 0 ty lr fv d' g' tid)) -∗
    uniq_blocked_root ty pm α lr (λ _, fbs) tid l.
  Proof.
    iIntros "$ (%fv & B & Upd) _ !>". iExists fv, fbs. iFrame "B".
    iApply (guarded_upd_mono with "[] Upd"). iIntros "(%d' & %g' & $ & G) !>".
    by iApply ofty_gho_gho_b.
  Qed.

  Lemma fbytes_at_rfbytes_at {𝔄} (ty: type 𝔄) (x₀: ~~𝔄) l fv fbs :
    fbytes_at ty l fv fbs -∗ rfbytes_at ty (syn_pmeta x₀) l fv fbs.
  Proof.
    iIntros "(%x & %Hx & B)". iExists x. iSplit; [done|].
    destruct (decide (syn_sized 𝔄)) as [Hs|Hs].
    - have ?: Sized 𝔄 by done.
      iSplit; [by rewrite !syn_pmeta_sized|]. by rewrite vbytes_frz_sized.
    - iDestruct (bytes_frz_own with "B") as "B".
      by iDestruct (bytes_own_unsized _ _ _ Hs with "B") as "[]".
  Qed.

  Lemma rfbytes_at_fbytes_at {𝔄} `{!Sized 𝔄} (ty: type 𝔄) pm l fv fbs :
    rfbytes_at ty pm l fv fbs -∗ fbytes_at ty l fv fbs.
  Proof.
    iIntros "(%x & %Hx & _ & B)". iExists x. iSplit; [done|]. by rewrite vbytes_frz_sized.
  Qed.

  Lemma pat_ok_norm κ {𝔄} p (r: prfn 𝔄) : pat_ok κ p -∗ pat_ok κ (norm_pat κ p r).
  Proof.
    iIntros "Ok". destruct r; [|iApply pat_ok_uniq_blocked; iApply guards_refl].
    destruct p; try done; rewrite /pat_ok /=; iDestruct "Ok" as "[$ _]".
  Qed.

  (** ** The contents of the leaf body

    The contents of the body of a unique borrow of [ty] at a state [(p, r)] and a byte
    state [bπ]: the bytes part of the leaf node and, unless the leaf is blocked, its ghost
    part with the time receipt in a lazy update for the lifetime of the type. (A blocked
    leaf is its inheritance, which gives back both parts.) *)
  Definition leaf_owned_lz {𝔄} (ty: type 𝔄) (p: lpat) (lr: place_rfn 𝔄) (fv: FValue)
      (d g: nat) (tid: thread_id) : iProp Σ :=
    match p with
    | PatUniqBlocked _ => True
    | _ => guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ofty_gho 0 ty lr fv d g tid)
    end%I.

  Definition leaf_contents {𝔄} (κp: lft) (ty: type 𝔄) (pm: ptr_meta) (p: lpat) (r: prfn 𝔄)
      (vπ: proph 𝔄) (bπ: proph (list fbyte)) (d g: nat) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ fv, leaf_root_b ty pm (norm_pat κp p r) (prfn_place_v r vπ) fv bπ tid l ∗
      leaf_owned_lz ty (norm_pat κp p r) (prfn_place_v r vπ) fv d g tid.

  (** The contents at a state that only differs by the normalization of the pattern. *)
  Lemma leaf_contents_norm {𝔄} κp κp' (ty: type 𝔄) pm p r vπ bπ d g tid l :
    leaf_contents κp ty pm p r vπ bπ d g tid l ⊣⊢
    leaf_contents κp' ty pm (norm_pat κp p r) (inl (prfn_place_v r vπ)) vπ bπ d g tid l.
  Proof. rewrite /leaf_contents. by destruct r; [destruct p|]. Qed.

  (** Forcing the bytes of the contents at a state with an unstructured refinement, with
      the mask [lazyB] and the death of a lifetime [κ] that includes all blocked
      lifetimes, without a guard for the lifetime of the type: exact bytes, with the
      ghost part and the joint equalizer of the byte state in a lazy update. *)
  Lemma leaf_contents_unblock_at {𝔄} κ κp (ty: type 𝔄) pm p lr vπ bπ d g tid l :
    llft_ctx -∗ pat_ok κ p -∗ [†κ] -∗ leaf_contents κp ty pm p (inl lr) vπ bπ d g tid l ={lazyB}=∗
      ∃ fv fbs, rfbytes_at ty pm l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
        (∃ d' g', ⧖(S d' `max` g') ∗ ofty_gho_b 0 ty lr bπ fv fbs d' g' tid).
  Proof.
    iIntros "#LFT #Ok #†κ (%fv & B & Upd)".
    iDestruct (pat_ok_norm _ _ (inl lr) with "Ok") as "{Ok} #Ok".
    change (norm_pat κp p (inl lr)) with (norm_pat κ p (inl lr)).
    rewrite /leaf_root_b /leaf_owned_lz.
    destruct (norm_pat κ p (inl lr)) as [|α| | | | | | ];
      try (iModIntro; iDestruct "B" as "[(%fbs & %Hb & B) _]"; iExists fv, fbs; iFrame "B";
        iApply (guarded_upd_mono with "[] Upd"); iIntros "[⧖ G] !>";
        iExists d, g; iFrame "⧖";
        rewrite (_: bπ = λ _, fbs); [by iApply ofty_gho_gho_b|fun_ext=> π; apply Hb]).
    iMod (pat_ok_dead with "LFT Ok †κ") as "[Dead _]"; [apply lazyB_NllftG|].
    iDestruct "B" as "[_ B]". by iMod ("B" with "Dead").
  Qed.

  (** Forcing the bytes of the contents, with the mask [lazyB] and the death of [κp]: all
      blocked lifetimes are included in [κp] ([pat_ok]). *)
  Lemma leaf_contents_unblock {𝔄} κp (ty: type 𝔄) pm p r vπ bπ d g tid l :
    llft_ctx -∗ pat_ok κp p -∗ [†κp] -∗ leaf_contents κp ty pm p r vπ bπ d g tid l ={lazyB}=∗
      ∃ fv fbs, rfbytes_at ty pm l fv fbs ∗ guarded_upd lazyE @[ty_lft ty]
        (∃ d' g', ⧖(S d' `max` g') ∗ ofty_gho_b 0 ty (prfn_place_v r vπ) bπ fv fbs d' g' tid).
  Proof.
    iIntros "#LFT #Ok #†κ C". iDestruct (pat_ok_norm _ _ r with "Ok") as "Ok'".
    rewrite (leaf_contents_norm κp κp). iApply (leaf_contents_unblock_at with "LFT Ok' †κ C").
  Qed.

  (** ** The payload

    The bytes of the contents, and their ownership predicate with the time receipt in a
    lazy update ([guarded_upd], with the mask [lazyE], for the lifetime [ty_lft ty] of
    the referent type). [uniq_payload_at] has exact bytes ([vbytes_frz]). *)
  Definition uniq_payload {𝔄} (ty: type 𝔄) (tid: thread_id) (l: thin_ptr)
      (x: ~~𝔄) (d g: nat) : iProp Σ :=
    rbytes ty x l ∗ guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid).
  Definition uniq_payload_at {𝔄} (ty: type 𝔄) (tid: thread_id) (l: thin_ptr)
      (x: ~~𝔄) (fbs: list fbyte) (d g: nat) : iProp Σ :=
    vbytes_frz ty l x fbs ∗
      guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid).
  Lemma uniq_payload_cell {𝔄} (ty: type 𝔄) tid l x d g :
    uniq_payload ty tid l x d g ⊣⊢
      rbytes ty x l ∗ guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid).
  Proof. done. Qed.

  Lemma uniq_payload_ex {𝔄} (ty: type 𝔄) tid l x d g :
    uniq_payload ty tid l x d g ⊣⊢ ∃ fbs, uniq_payload_at ty tid l x fbs d g.
  Proof.
    rewrite /uniq_payload /uniq_payload_at /rbytes vbytes_own_frz. iSplit.
    - iIntros "[[%fbs B] U]". iExists fbs. iFrame.
    - iIntros "(%fbs & B & U)". iFrame.
  Qed.
  Lemma uniq_payload_at_payload {𝔄} (ty: type 𝔄) tid l x fbs d g :
    uniq_payload_at ty tid l x fbs d g -∗ uniq_payload ty tid l x d g.
  Proof. rewrite uniq_payload_ex. iIntros "P". by iExists fbs. Qed.

  (** The bytes of a payload under a later are timeless. *)
  Lemma uniq_payload_ex_later {𝔄} (ty: type 𝔄) tid l x d g :
    ▷ uniq_payload ty tid l x d g -∗ ◇ ∃ fbs, ⌜∀ π, pbrel (vπ x π) fbs⌝ ∗
      ▷ uniq_payload_at ty tid l x fbs d g.
  Proof.
    rewrite uniq_payload_ex. iIntros "P". iMod (bi.later_exist_except_0 with "P") as (fbs) "[>B U]".
    iDestruct (vbytes_frz_pbrel with "B") as %?. iModIntro. iExists fbs. by iFrame.
  Qed.

  (** A non-lazy payload. *)
  Lemma uniq_payload_intro {𝔄} (ty: type 𝔄) tid l x d g :
    ⧖(S d `max` g) -∗ ty.(ty_gho_own) x d g tid -∗ rbytes ty x l -∗
    uniq_payload ty tid l x d g.
  Proof.
    rewrite uniq_payload_cell. iIntros "⧖ Gho Pt". iFrame "Pt". iApply guarded_upd_intro.
    iModIntro. iFrame.
  Qed.

  Lemma uniq_payload_intro_later {𝔄} (ty: type 𝔄) tid l x d g :
    ▷ (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ rbytes ty x l) -∗
    ▷ uniq_payload ty tid l x d g.
  Proof. iIntros "(⧖ & Gho & Pt) !>". iApply (uniq_payload_intro with "⧖ Gho Pt"). Qed.

  Lemma uniq_payload_at_intro_later {𝔄} (ty: type 𝔄) tid l x fbs d g :
    ▷ (⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ vbytes_frz ty l x fbs) -∗
    ▷ uniq_payload_at ty tid l x fbs d g.
  Proof.
    iIntros "(⧖ & Gho & Pt) !>". iFrame "Pt". iApply guarded_upd_intro. iModIntro. iFrame.
  Qed.

  (** Running the lazy update of a payload, given a guard for the lifetime of the
      type. *)
  Lemma uniq_payload_run {𝔄} (ty: type 𝔄) tid l x d g E G :
    Timeless G → lazyE ⊆ E →
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ uniq_payload ty tid l x d g ={E}=∗
      G ∗ ⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ rbytes ty x l.
  Proof.
    iIntros (??) "Gk G [Pt P]".
    iMod (guarded_upd_run with "Gk G P") as "($ & $ & $)"; done.
  Qed.

  Lemma uniq_payload_at_run {𝔄} (ty: type 𝔄) tid l x fbs d g E G :
    Timeless G → lazyE ⊆ E →
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗ uniq_payload_at ty tid l x fbs d g ={E}=∗
      G ∗ ⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ vbytes_frz ty l x fbs.
  Proof.
    iIntros (??) "Gk G [Pt P]".
    iMod (guarded_upd_run with "Gk G P") as "($ & $ & $)"; done.
  Qed.

  (** Running the lazy update of a payload that is under a later, with a later
      credit. *)
  Lemma uniq_payload_force {𝔄} (ty: type 𝔄) tid l x d g E G :
    Timeless G → lazyE ⊆ E →
    (G &&{↑NllftG}&&> @[ty_lft ty]) -∗ G -∗
    £1 -∗ ▷ uniq_payload ty tid l x d g ={E}=∗
      G ∗ ⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid ∗ rbytes ty x l.
  Proof.
    iIntros (??) "Gk G £ P".
    iMod (lc_fupd_elim_later with "£ P") as "P".
    by iApply (uniq_payload_run with "Gk G P").
  Qed.

  (** ** Bodies of unique borrows

    The pinned body of a borrow with the leaf [OfTy ty] as core: the state [(p, r)] (in
    the ghost variable [cell_γ c], at some byte state: the byte state of a state is read only
    by the owner of a compound body, [cpd_body]), and the contents of the leaf at that state,
    whose byte state is the bytes component of the controller. *)
  Definition uniq_gbody {𝔄} (κp: lft) (ty: type 𝔄) (pm: ptr_meta) (tid: thread_id) (l: thin_ptr)
      (c: ~~ (uniq_cellₛ 𝔄)) (wπ: proph (uniq_cellₛ 𝔄)) : iProp Σ :=
    ∃ (p: lpat) (r: prfn 𝔄), pat_ok κp p ∗
      ⌜prfn_den_ok r (λ π, (wπ π).1)⌝ ∗
      (∃ tπ, ghost_var (cell_γ c) (1/2) (lstate_t p r tπ)) ∗
      leaf_contents κp ty pm p r (λ π, (wπ π).1) (λ π, (wπ π).2.1) (cell_d c) (cell_g c) tid l.

  Lemma uniq_gbody_cell {𝔄} κp (ty: type 𝔄) pm tid l (x: ~~𝔄) d g γ wπ :
    uniq_gbody κp ty pm tid l (uniq_cell x d g γ) wπ ⊣⊢
    ∃ p r, pat_ok κp p ∗ ⌜prfn_den_ok r (λ π, (wπ π).1)⌝ ∗
      (∃ tπ, ghost_var γ (1/2) (lstate_t p r tπ)) ∗
      leaf_contents κp ty pm p r (λ π, (wπ π).1) (λ π, (wπ π).2.1) d g tid l.
  Proof. by rewrite /uniq_gbody cell_d_uniq_cell cell_g_uniq_cell cell_γ_uniq_cell. Qed.

  (** The pinned body of a borrow whose core is a compound place, with the node [node]
      (see [typing/ltype.v]), indexed by the byte state: the contents are both a lazy
      update of the node, and the contents of the leaf [OfTy ty] of the folded type [ty]
      (at a structured refinement, the leaf is blocked at [κp], [norm_pat]), at the
      same byte state. The second view is the one that the closing view shift of the
      borrow, which goes back to the body of [&uniq], uses ([cpd_body_leaf]): it needs no
      update. *)
  Definition cpd_contents {𝔄} (κp: lft) (ty: type 𝔄) (pm: ptr_meta)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (p: lpat) (r: prfn 𝔄) (tπ: proph btree) (d g: nat) (tid: thread_id) (l: thin_ptr)
      : iProp Σ :=
    guarded_upd lazyE @[ty_lft ty]
      (⧖(S d `max` g) ∗ ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ node p r tπ' d g tid l) ∧
    leaf_contents κp ty pm p r (prfn_den r) (λ π, bt_bytes (tπ π)) d g tid l.

  (** The byte state of a compound body ([btree]) has the bytes of the controller, whose value
      is the denotation of the refinement; it is pinned in the state ([lstate_t]). The node
      of the contents is at a byte state [tπ'] with the same bytes ([bt_agree]). *)
  Definition cpd_body {𝔄} (κp: lft) (ty: type 𝔄) (pm: ptr_meta)
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      (tid: thread_id) (l: thin_ptr)
      (c: ~~ (uniq_cellₛ 𝔄)) (wπ: proph (uniq_cellₛ 𝔄)) : iProp Σ :=
    ∃ (p: lpat) (r: prfn 𝔄) (tπ: proph btree), pat_ok κp p ∗
      ⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗ ⌜∀ π, (wπ π).1 = prfn_den r π⌝ ∗
      ⌜prfn_bok r tπ⌝ ∗ ghost_var (cell_γ c) (1/2) (lstate_t p r tπ) ∗
      cpd_contents κp ty pm node p r tπ (cell_d c) (cell_g c) tid l.

  Lemma cpd_body_cell {𝔄} κp (ty: type 𝔄) pm
      (node: lpat → prfn 𝔄 → proph btree → nat → nat → thread_id → thin_ptr → iProp Σ)
      tid l (x: ~~𝔄) d g γ wπ :
    cpd_body κp ty pm node tid l (uniq_cell x d g γ) wπ ⊣⊢
    ∃ p r tπ, pat_ok κp p ∗ ⌜∀ π, bt_bytes (tπ π) = (wπ π).2.1⌝ ∗
      ⌜∀ π, (wπ π).1 = prfn_den r π⌝ ∗ ⌜prfn_bok r tπ⌝ ∗
      ghost_var γ (1/2) (lstate_t p r tπ) ∗ cpd_contents κp ty pm node p r tπ d g tid l.
  Proof. by rewrite /cpd_body cell_d_uniq_cell cell_g_uniq_cell cell_γ_uniq_cell. Qed.

  Lemma leaf_contents_ext {𝔄} κp (ty: type 𝔄) pm p r vπ vπ' bπ bπ' d g tid l :
    (∀ π, vπ π = vπ' π) → (∀ π, bπ π = bπ' π) →
    leaf_contents κp ty pm p r vπ bπ d g tid l ⊣⊢ leaf_contents κp ty pm p r vπ' bπ' d g tid l.
  Proof.
    intros Hv Hb. rewrite (_: vπ = vπ'); [|by fun_ext]. by rewrite (_: bπ = bπ'); [|by fun_ext].
  Qed.

  Lemma cpd_body_leaf {𝔄} κp (ty: type 𝔄) pm node tid l c wπ :
    cpd_body κp ty pm node tid l c wπ -∗ uniq_gbody κp ty pm tid l c wπ.
  Proof.
    iIntros "(%p & %r & %tπ & Ok & %Hb & %Hw & _ & Gh & C)". iDestruct "C" as "[_ C]".
    iExists p, r. iFrame "Ok".
    iSplit; [iPureIntro; exact Hw|]. iSplitL "Gh"; [by iExists tπ|].
    iApply (leaf_contents_ext with "C"); [|done].
    intros π. by rewrite Hw.
  Qed.

  Lemma cpd_contents_guarded {𝔄} κp (ty: type 𝔄) pm node p r tπ d g tid l :
    cpd_contents κp ty pm node p r tπ d g tid l -∗
    guarded_upd lazyE @[ty_lft ty]
      (⧖(S d `max` g) ∗ ∃ tπ', ⌜bt_agree tπ tπ'⌝ ∗ node p r tπ' d g tid l).
  Proof. by iIntros "[$ _]". Qed.

  (** Contents of a compound body from the exact payload of the folded type, at a
      structured refinement [r] of the same denotation, given a conversion of the payload
      (with the root bytes) into the node at the byte state of the bytes. *)
  Lemma cpd_contents_payload {𝔄} κp (ty: type 𝔄) node p (rs: prfn_struct 𝔄) x t fbs d g tid l :
    bt_bytes t = fbs → (∀ π, prfn_den (inr rs) π = vπ x π) →
    (∀ d g, ty.(ty_gho_own) x d g tid ∗ vbytes_frz ty l x fbs ⊢
      |={lazyE}=> ∃ tπ', ⌜bt_agree (λ _, t) tπ'⌝ ∗ node p (inr rs) tπ' d g tid l) →
    uniq_payload_at ty tid l x fbs d g -∗
    cpd_contents κp ty (syn_pmeta x) node p (inr rs) (λ _, t) d g tid l.
  Proof.
    iIntros (<- Hden Hconv) "[Pt Upd]". iDestruct (vbytes_frz_pbrel with "Pt") as %Hp.
    have Hd: ∀ π, place_rfn_den (prfn_place_v (inr rs) (prfn_den (inr rs))) π = vπ x π.
    { intros π. by rewrite /= Hden. }
    iSplit.
    - iApply (guarded_upd_mono with "[Pt] Upd"). iIntros "[$ Gho]".
      iApply Hconv. iFrame.
    - iDestruct "Pt" as "[% (%R & %fv & Pt)]". iDestruct "Pt" as "(Pt1 & %HPt & Pt2)".
      destruct HPt as (? & ? & Hfv). iExists fv.
      rewrite /leaf_root_b /leaf_owned_lz /=. iSplitL; [|done].
      iApply uniq_blocked_root_intro.
      { iApply proph_obs_true=> π. rewrite Hd. apply Hp. }
      iExists fv. iSplitL "Pt1 Pt2"; [iExists x; iSplit; [done|]; iSplit; [done|];
        iSplit; [done|]; iExists R, fv; by iFrame|].
      iApply (guarded_upd_mono with "[] Upd"). iIntros "[⧖ Gho] !>". iExists d, g. iFrame "⧖".
      iExists x. iFrame "Gho". iSplit; [done|]. rewrite /place_rfn_rel /=. iNext.
      iApply (proph_eqz_eq with "[]"); [done| |iApply proph_eqz_refl]. fun_ext=> π /=.
      by rewrite Hden.
  Qed.

  (** The persistent part of a unique borrow. *)
  Definition uniq_persγ {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (ξi: positive) (idx: Idx)
      (κ κp: lft) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    proph_idx_bor_gen κ (uniq_prvar x ξi) idx (uniq_gbody κp ty (syn_pmeta x) tid l).

  Definition uniq_bodyγ {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (ξi: positive) (d g: nat) (idx: Idx)
      (κ κp: lft) (γ: gname) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    uniq_tokγ x ξi d g idx γ ∗ ⧗1 ∗ uniq_persγ ty x ξi idx κ κp tid l.

  Definition uniq_body {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (ξi: positive) (d: nat) (g: nat) (idx: Idx)
      (κ: lft) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ κp γ, uniq_pat_lft κ κp ∗ uniq_bodyγ ty x ξi d g idx κ κp γ tid l.

  Definition uniq_body_pers_component {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (ξi: positive) (d: nat) (g: nat) (idx: Idx)
      (κ: lft) (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ κp, uniq_pat_lft κ κp ∗ uniq_persγ ty x ξi idx κ κp tid l.

  Global Instance uniq_persγ_persistent {𝔄} (ty: type 𝔄) x ξi idx κ κp tid l :
    Persistent (uniq_persγ ty x ξi idx κ κp tid l).
  Proof. rewrite /uniq_persγ. apply proph_idx_bor_gen_persistent. Qed.

  Global Instance uniq_body_pers_component_persistent {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l :
    Persistent (uniq_body_pers_component ty x ξi d g idx κ tid l).
  Proof.
    rewrite /uniq_body_pers_component. apply bi.exist_persistent=> κp.
    apply bi.sep_persistent; [apply _|apply uniq_persγ_persistent].
  Qed.

  Lemma uniq_body_unfold {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l :
    uniq_body ty x ξi d g idx κ tid l ⊣⊢
      ∃ κp γ, uniq_pat_lft κ κp ∗ uniq_tokγ x ξi d g idx γ ∗ ⧗1 ∗ uniq_persγ ty x ξi idx κ κp tid l.
  Proof. done. Qed.

  Lemma uniq_body_from_parts {𝔄} (ty: type 𝔄) x ξi d g idx κ κp γ tid l :
    uniq_pat_lft κ κp -∗ uniq_tokγ x ξi d g idx γ -∗ ⧗1 -∗ uniq_persγ ty x ξi idx κ κp tid l -∗
    uniq_body ty x ξi d g idx κ tid l.
  Proof. iIntros "? ? ? ?". iExists κp, γ. iFrame. Qed.

  Lemma uniq_body_pers_component_impl {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (ξi: positive) (d: nat) (g: nat) (idx: Idx) (κ: lft) (tid: thread_id) (l: thin_ptr)
    : uniq_body ty x ξi d g idx κ tid l -∗ uniq_body_pers_component ty x ξi d g idx κ tid l.
  Proof. iIntros "(%κp & %γ & ? & _ & _ & ?)". iExists κp. iFrame. Qed.

  (** ** Retargeting

    The prophecy variable of a unique borrow only depends on the current value
    through an inhabitedness proof; we can thus change it at will. *)

  Lemma uniq_bor_tok_retarget {𝔄} (x x': ~~ 𝔄) ξi c idx :
    proph_bor_tok (uniq_prvar x ξi) c idx ⊣⊢ proph_bor_tok (uniq_prvar x' ξi) c idx.
  Proof.
    rewrite /uniq_prvar /uniq_cell_tyi.
    by rewrite (proof_irrel (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x inhabitant)))
                           (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x' inhabitant)))).
  Qed.

  Lemma uniq_idx_bor_gen_retarget {𝔄} κ (x x': ~~ 𝔄) ξi idx
      (P: ~~ (uniq_cellₛ 𝔄) → proph (uniq_cellₛ 𝔄) → iProp Σ) :
    proph_idx_bor_gen κ (uniq_prvar x ξi) idx P ⊣⊢ proph_idx_bor_gen κ (uniq_prvar x' ξi) idx P.
  Proof.
    rewrite /uniq_prvar /uniq_cell_tyi.
    by rewrite (proof_irrel (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x inhabitant)))
                           (@to_inh_syn_type (uniq_cellₛ 𝔄) (uniq_cell_dflt (vπ x' inhabitant)))).
  Qed.

  Lemma uniq_tokγ_retarget {𝔄} (x x': ~~ 𝔄) ξi d g idx γ :
    ghost_var γ (1/2) (lstate_triv x) ∗ proph_bor_tok (uniq_prvar x' ξi) (uniq_cell x d g γ) idx ⊣⊢
    uniq_tokγ x ξi d g idx γ.
  Proof. by rewrite /uniq_tokγ (uniq_bor_tok_retarget x x'). Qed.

  (** The body of a unique borrow is at the metadata of its value (the fixed length of a
      slice, §4.5 of [design_docs/layout-meta-and-slices.md]): retargeting keeps it. *)
  Lemma uniq_persγ_retarget {𝔄} (ty: type 𝔄) (x x': ~~ 𝔄) ξi idx κ κp tid l :
    syn_pmeta x = syn_pmeta x' →
    uniq_persγ ty x ξi idx κ κp tid l ⊣⊢ uniq_persγ ty x' ξi idx κ κp tid l.
  Proof. intros Hpm. rewrite /uniq_persγ Hpm. apply uniq_idx_bor_gen_retarget. Qed.

  Lemma uniq_pers_component_retarget {𝔄} (ty: type 𝔄) (x x': ~~ 𝔄) ξi d g d' g' idx κ tid l :
    syn_pmeta x = syn_pmeta x' →
    uniq_body_pers_component ty x ξi d g idx κ tid l ⊣⊢
      uniq_body_pers_component ty x' ξi d' g' idx κ tid l.
  Proof.
    intros Hpm. rewrite /uniq_body_pers_component. by setoid_rewrite (uniq_persγ_retarget ty x x').
  Qed.

  (** For a sized type, all values have the metadata [PMThin]. *)
  Lemma syn_pmeta_eq_sized {𝔄} `{!Sized 𝔄} (x x': ~~ 𝔄) : syn_pmeta x = syn_pmeta x'.
  Proof. by rewrite !syn_pmeta_sized. Qed.

  (** ** Composing the equalizer of the controller of a unique borrow *)

  Lemma cell_pmeta_uniq_cell {𝔄} (x: ~~𝔄) d g γ : cell_pmeta (uniq_cell x d g γ) = syn_pmeta x.
  Proof. done. Qed.

  (** The controller prophecy at the value [x] and the bytes [fbs], with the depth and the
      ghost name of [uniq_cell x d g γ]. *)
  Definition uniq_cellπ {𝔄} (x: ~~𝔄) (fbs: list fbyte) (d g: nat) (γ: gname)
      : proph (uniq_cellₛ 𝔄) :=
    λ π, (vπ x π, (fbs, (uniq_cell x d g γ).2.2)).

  Lemma pc_cstr_cellπ {𝔄} (x x': ~~𝔄) fbs d g γ d' g' γ' π :
    syn_pmeta x' = syn_pmeta x → (∀ π, pbrel (vπ x' π) fbs) →
    pc_cstr (uniq_cell x d g γ) (uniq_cellπ x' fbs d' g' γ' π).
  Proof.
    intros Hm Hb. apply pc_cstr_uniq_intro; [|apply Hb]. rewrite /uniq_cellπ /=.
    by rewrite sem_pmeta_vπ.
  Qed.

  (** The constraint of a unique borrow depends only on the value and the bytes. *)
  Lemma pc_cstr_uniq_ext {𝔄} (x: ~~ (uniq_cellₛ 𝔄)) (v v': uniq_cellₛ 𝔄) :
    v'.1 = v.1 → v'.2.1 = v.2.1 → pc_cstr x v → pc_cstr x v'.
  Proof.
    intros H1 H2 [Hm Hb]. split; [by rewrite /cell_smeta /= H1|]. move: Hb.
    rewrite /cell_brel /cell_brel_snd /=. by rewrite H1 H2.
  Qed.

  (** The prophecy of the controller of a unique borrow at the value [x'] and bytes related to
      it: it satisfies the constraint. *)
  Lemma uniq_pc_upd_cellπ {𝔄} (x x': ~~𝔄) d g γ d' g' γ' d'' g'' γ'' fbs wπ :
    syn_pmeta x' = syn_pmeta x → (∀ π, pbrel (vπ x' π) fbs) →
    ⊢ pc_upd (uniq_cell x d g γ) wπ (uniq_cell x' d' g' γ') (uniq_cellπ x' fbs d'' g'' γ'').
  Proof.
    intros Hm Hb. iApply (pc_upd_obs (uniq_cell x d g γ) (uniq_cell x' d' g' γ')); [done|].
    iApply proph_obs_true=> π. by apply pc_cstr_cellπ.
  Qed.

  (** Changing the controller of a unique borrow: the new controller prophecy has the
      metadata of the value and related bytes. *)
  Lemma uniq_pc_upd {𝔄} (x x': ~~𝔄) d g γ d' g' γ' wπ wπ' :
    syn_pmeta x' = syn_pmeta x →
    ⟨π, sem_pmeta (wπ' π).1 = syn_pmeta x ∧ pbrel (wπ' π).1 (wπ' π).2.1⟩ -∗
    pc_upd (uniq_cell x d g γ) wπ (uniq_cell x' d' g' γ') wπ'.
  Proof.
    iIntros (?) "O". iApply (pc_upd_obs (uniq_cell x d g γ) (uniq_cell x' d' g' γ')); [done|].
    iApply (proph_obs_impl with "O")=> π [??].
    by apply pc_cstr_uniq_intro.
  Qed.

  (** Changing the refinement of the controller of a unique borrow to one of the same
      metadata, at a byte state related to it. *)
  Lemma uniq_pc_upd_rfn {𝔄} (x x': ~~𝔄) d g γ d' g' γ' wπ (r r': prfn 𝔄) tπ' :
    syn_pmeta x' = syn_pmeta x → (∀ π, (wπ π).1 = prfn_den r π) →
    ⟨π, pc_cstr (uniq_cell x d g γ) (wπ π)⟩ -∗
    ⟨π, sem_pmeta (prfn_den r' π) = sem_pmeta (prfn_den r π)⟩ -∗
    ⟨π, pbrel (prfn_den r' π) (bt_bytes (tπ' π))⟩ -∗
    ⟨π, pc_cstr (uniq_cell x d g γ)
      (prfn_den r' π, (bt_bytes (tπ' π), (uniq_cell x' d' g' γ').2.2))⟩.
  Proof.
    iIntros (? Hw) "O Hr Hb". iCombine "O Hr" as "O". iCombine "O Hb" as "O".
    iApply (proph_obs_impl with "O")=> π [[O Hr] Hb]. apply pc_cstr_uniq_intro; [|exact Hb].
    destruct O as [O _]. simpl in *.
    rewrite Hr -Hw. exact O.
  Qed.

  (** Composing the joint equalizer of the value and the bytes of the controller with the
      controller (the constraint of a unique borrow relates the two). *)
  Lemma uniq_ctrl_eqz {𝔄} (x₀: ~~𝔄) ξi c (wπ: proph (uniq_cellₛ 𝔄)) (uπ: proph 𝔄)
      (bπ: proph (list fbyte)) :
    proph_ctx -∗ ⟨π, sem_pmeta (uπ π) = syn_pmeta c.1 ∧ pbrel (uπ π) (bπ π)⟩ -∗
    .PC[uniq_prvar x₀ ξi] c wπ -∗ (λ π, ((wπ π).1, (wπ π).2.1)) :== (λ π, (uπ π, bπ π)) -∗
    (λ π, ((π (uniq_prvar x₀ ξi)).1, (π (uniq_prvar x₀ ξi)).2.1)) :== (λ π, (uπ π, bπ π)).
  Proof.
    iIntros "#PROPH #Ou Pc Eqz".
    pose s := λ ab: 𝔄 * list fbyte, ((ab.1, (ab.2, (1%positive, (1%positive, 1%positive))))
      : uniq_cellₛ 𝔄).
    iApply (proph_ctrl_eqz_compose (uniq_prvar x₀ ξi) c wπ (λ a: uniq_cellₛ 𝔄, (a.1, a.2.1))
      s with "PROPH [] Pc Eqz"); [by intros [??]|].
    iApply (proph_obs_impl with "Ou")=> π [??]. by apply pc_cstr_uniq_intro.
  Qed.

  (** ** Non-expansiveness *)

  Lemma ofty_gho_ne {𝔄} n m (ty ty': type 𝔄) lr fv d g tid tid' :
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid') →
    ofty_gho m ty lr fv d g tid ≡{n}≡ ofty_gho m ty' lr fv d g tid'.
  Proof.
    intros Hg. rewrite /ofty_gho. f_equiv=> x. rewrite (ty_fval_same ty ty').
    do 2 f_equiv. f_equiv. apply Hg.
  Qed.

  Lemma ofty_gho_b_ne {𝔄} n m (ty ty': type 𝔄) lr bπ fv fbs d g tid tid' :
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid') →
    ofty_gho_b m ty lr bπ fv fbs d g tid ≡{n}≡ ofty_gho_b m ty' lr bπ fv fbs d g tid'.
  Proof.
    intros Hg. rewrite /ofty_gho_b. f_equiv=> x. rewrite (ty_fval_same ty ty').
    do 2 f_equiv. f_equiv. apply Hg.
  Qed.

  Lemma rfbytes_at_same {𝔄} (ty ty': type 𝔄) pm l fv fbs :
    rfbytes_at ty pm l fv fbs ⊣⊢ rfbytes_at ty' pm l fv fbs.
  Proof.
    rewrite /rfbytes_at. setoid_rewrite (ty_fval_same ty ty').
    by setoid_rewrite (vbytes_frz_same ty ty').
  Qed.

  Lemma rfbytes_at_thin_ptr {𝔄} (ty: type 𝔄) pm l l' fv fbs :
    (∀ x fbs, vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty l' x fbs) →
    rfbytes_at ty pm l fv fbs ⊣⊢ rfbytes_at ty pm l' fv fbs.
  Proof. intros Hl. rewrite /rfbytes_at. by setoid_rewrite Hl. Qed.

  Lemma leaf_contents_ne {𝔄} n κp (ty ty': type 𝔄) pm p r vπ bπ d g tid tid' l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid') →
    leaf_contents κp ty pm p r vπ bπ d g tid l ≡{n}≡ leaf_contents κp ty' pm p r vπ bπ d g tid' l.
  Proof.
    intros Hl Hg. rewrite /leaf_contents. f_equiv=> fv.
    rewrite /leaf_root_b /leaf_owned_lz. generalize (norm_pat κp p r) (prfn_place_v r vπ)=> {}p lr.
    have Hl': ∀ fv, lr_fval ty lr fv ↔ lr_fval ty' lr fv.
    { intros. destruct lr; rewrite /lr_fval //. by rewrite (ty_fval_same ty ty'). }
    have Hub: (((∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗ rfbytes_at ty pm l fv fbs) ∗ ⌜lr_fval ty lr fv⌝) ∗
      guarded_upd lazyE @[ty_lft ty] (⧖(S d `max` g) ∗ ofty_gho 0 ty lr fv d g tid))%I ≡{n}≡
      (((∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗ rfbytes_at ty' pm l fv fbs) ∗ ⌜lr_fval ty' lr fv⌝) ∗
      guarded_upd lazyE @[ty_lft ty'] (⧖(S d `max` g) ∗ ofty_gho 0 ty' lr fv d g tid'))%I.
    { setoid_rewrite (rfbytes_at_same ty ty'). rewrite (guarded_upd_lft_equiv _ _ _ _ Hl).
      f_equiv; [f_equiv; by rewrite Hl'|]. f_equiv. f_equiv. by apply ofty_gho_ne. }
    (* [PatUniqBlocked] separately: [f_equiv] takes long to fail on it. *)
    destruct p as [|α| | | | | | ]; try exact Hub.
    rewrite /uniq_blocked_root. do 4 f_equiv. f_equiv=> fv'. f_equiv=> fbs.
    rewrite (rfbytes_at_same ty ty') (guarded_upd_lft_equiv _ _ _ _ Hl). f_equiv.
    f_equiv. do 2 (f_equiv=>?). f_equiv. by apply ofty_gho_b_ne.
  Qed.

  Lemma uniq_gbody_ne {𝔄} n κp (ty ty': type 𝔄) pm tid l c wπ :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid) →
    uniq_gbody κp ty pm tid l c wπ ≡{n}≡ uniq_gbody κp ty' pm tid l c wπ.
  Proof.
    intros Hl Hg. rewrite /uniq_gbody. f_equiv=> p. f_equiv=> r.
    do 3 f_equiv. by apply leaf_contents_ne.
  Qed.

  Lemma uniq_gbody_proper {𝔄} κp (ty ty': type 𝔄) pm tid tid' l c wπ :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ⊣⊢ ty'.(ty_gho_own) x d g tid') →
    uniq_gbody κp ty pm tid l c wπ ⊣⊢ uniq_gbody κp ty' pm tid' l c wπ.
  Proof.
    intros Hl Hg. apply equiv_dist=> n. rewrite /uniq_gbody. f_equiv=> p. f_equiv=> r.
    do 3 f_equiv. apply leaf_contents_ne; [done|]=> x d g. by rewrite Hg.
  Qed.

  Lemma uniq_gbody_thin_ptr {𝔄} κp (ty: type 𝔄) pm tid l l' c wπ :
    (∀ x fbs, vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty l' x fbs) →
    uniq_gbody κp ty pm tid l c wπ ⊣⊢ uniq_gbody κp ty pm tid l' c wπ.
  Proof.
    intros Hl. rewrite /uniq_gbody /leaf_contents. f_equiv=> p. f_equiv=> r.
    do 3 f_equiv. f_equiv=> fv. f_equiv.
    rewrite /leaf_root_b. generalize (norm_pat κp p r) (prfn_place_v r (λ π, (wπ π).1))=> {}p lr.
    destruct p as [|α| | | | | | ]; try by setoid_rewrite (rfbytes_at_thin_ptr ty _ l l').
    rewrite /uniq_blocked_root. do 3 f_equiv. f_equiv=> fv'. f_equiv=> fbs.
    by rewrite (rfbytes_at_thin_ptr ty _ l l').
  Qed.

  Lemma uniq_body_thin_ptr {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l l' :
    (∀ x fbs, vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty l' x fbs) →
    uniq_body ty x ξi d g idx κ tid l ⊣⊢ uniq_body ty x ξi d g idx κ tid l'.
  Proof.
    intros Hl. rewrite /uniq_body /uniq_bodyγ /uniq_persγ. do 2 (f_equiv=>?).
    do 3 f_equiv. apply proph_idx_bor_gen_proper=> c wπ. by apply uniq_gbody_thin_ptr.
  Qed.

  Lemma uniq_body_ne {𝔄} n (ty ty': type 𝔄) x ξi d g idx κ tid l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid) →
    uniq_body ty x ξi d g idx κ tid l ≡{n}≡ uniq_body ty' x ξi d g idx κ tid l.
  Proof.
    intros Hl Hg. rewrite /uniq_body /uniq_bodyγ /uniq_persγ. do 2 (f_equiv=>?).
    do 3 f_equiv. apply proph_idx_bor_gen_ne=> c wπ. by apply uniq_gbody_ne.
  Qed.

  Lemma uniq_body_contractive {𝔄} n (ty ty': type 𝔄) x ξi d g idx κ tid l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, dist_later n (ty.(ty_gho_own) x d g tid) (ty'.(ty_gho_own) x d g tid)) →
    uniq_body ty x ξi d g idx κ tid l ≡{n}≡ uniq_body ty' x ξi d g idx κ tid l.
  Proof.
    intros Hl Hg. rewrite /uniq_body /uniq_bodyγ /uniq_persγ. do 2 (f_equiv=>?).
    do 3 f_equiv. apply proph_idx_bor_gen_contractive=> c wπ.
    destruct n as [|n]; [split; lia|]. apply dist_later_S.
    apply uniq_gbody_ne; [done|]=> x1 d1 g1.
    have := Hg x1 d1 g1. by rewrite dist_later_S.
  Qed.

  Lemma uniq_body_proper {𝔄} (ty ty': type 𝔄) x ξi d g idx κ tid tid' l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ⊣⊢ ty'.(ty_gho_own) x d g tid') →
    uniq_body ty x ξi d g idx κ tid l ⊣⊢ uniq_body ty' x ξi d g idx κ tid' l.
  Proof.
    intros Hl Hg. rewrite /uniq_body /uniq_bodyγ /uniq_persγ. do 2 (f_equiv=>?).
    do 3 f_equiv. apply proph_idx_bor_gen_proper=> c wπ. by apply uniq_gbody_proper.
  Qed.

  Lemma uniq_pers_component_ne {𝔄} n (ty ty': type 𝔄) x ξi d g idx κ tid l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ≡{n}≡ ty'.(ty_gho_own) x d g tid) →
    uniq_body_pers_component ty x ξi d g idx κ tid l ≡{n}≡
      uniq_body_pers_component ty' x ξi d g idx κ tid l.
  Proof.
    intros Hl Hg. rewrite /uniq_body_pers_component /uniq_persγ. f_equiv=>?.
    f_equiv. apply proph_idx_bor_gen_ne=> c wπ. by apply uniq_gbody_ne.
  Qed.

  Lemma uniq_pers_component_contractive {𝔄} n (ty ty': type 𝔄) x ξi d g idx κ tid l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, dist_later n (ty.(ty_gho_own) x d g tid) (ty'.(ty_gho_own) x d g tid)) →
    uniq_body_pers_component ty x ξi d g idx κ tid l ≡{n}≡
      uniq_body_pers_component ty' x ξi d g idx κ tid l.
  Proof.
    intros Hl Hg. rewrite /uniq_body_pers_component /uniq_persγ. f_equiv=>?.
    f_equiv. apply proph_idx_bor_gen_contractive=> c wπ.
    destruct n as [|n]; [split; lia|]. apply dist_later_S.
    apply uniq_gbody_ne; [done|]=> x1 d1 g1.
    have := Hg x1 d1 g1. by rewrite dist_later_S.
  Qed.

  Lemma uniq_pers_component_proper {𝔄} (ty ty': type 𝔄) x ξi d g idx κ tid tid' l :
    (⊢ ty_lft ty ≡ₗ ty_lft ty') →
    (∀ x d g, ty.(ty_gho_own) x d g tid ⊣⊢ ty'.(ty_gho_own) x d g tid') →
    uniq_body_pers_component ty x ξi d g idx κ tid l ⊣⊢
      uniq_body_pers_component ty' x ξi d g idx κ tid' l.
  Proof.
    intros Hl Hg. rewrite /uniq_body_pers_component /uniq_persγ. f_equiv=>?.
    f_equiv. apply proph_idx_bor_gen_proper=> c wπ. by apply uniq_gbody_proper.
  Qed.

  (** ** The trivial state *)

  (** Frozen bytes depend on the value only through its fancy value. *)
  Lemma vbytes_frz_fval {𝔄} (ty: type 𝔄) l x x' fbs :
    ty.(ty_fval) x = ty.(ty_fval) x' → vbytes_frz ty l x fbs ⊣⊢ vbytes_frz ty l x' fbs.
  Proof.
    intros Hx. destruct (ty.(ty_fval) x) as [fv|] eqn:H.
    - have Hm := ty_vmty_fval ty x x' fv H (eq_sym Hx).
      by rewrite /vbytes_frz /ty_vfbytes /ty_vsize Hm H -Hx.
    - iSplit; iIntros "[_ (%R & %fv & _ & %Hf & _)]"; destruct Hf as (_ & _ & Hf); congruence.
  Qed.

  (** Frozen bytes are related to every value of the same fancy value. *)
  Lemma vbytes_frz_pbrel_all {𝔄} (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs -∗ ⌜∀ x', ty.(ty_fval) x' = ty.(ty_fval) x → ∀ π, pbrel (vπ x' π) fbs⌝.
  Proof.
    iIntros "B" (x' Hx'). rewrite (vbytes_frz_fval ty l x x'); [|done].
    by iApply vbytes_frz_pbrel.
  Qed.

  Lemma vbytes_frz_length {𝔄} (ty: type 𝔄) l x fbs :
    vbytes_frz ty l x fbs -∗ ⌜length fbs = ty_vsize ty x⌝.
  Proof. by iIntros "(_ & %R & %fv & _ & [[% _] _] & _)". Qed.

  (** The bytes of a zero-sized value are empty. *)
  Lemma vbytes_own_zst {𝔄} (ty: type 𝔄) l x :
    ty_vsize ty x = 0 → vbytes_own ty l x -∗ vbytes_frz ty l x [].
  Proof.
    iIntros (Hz) "B". rewrite vbytes_own_frz. iDestruct "B" as (fbs) "B".
    iDestruct (vbytes_frz_length with "B") as %Hl. rewrite Hz in Hl.
    by destruct fbs.
  Qed.

  Lemma rfbytes_at_vbytes_frz {𝔄} (ty: type 𝔄) pm l x fv fbs :
    ty.(ty_fval) x = Some fv → rfbytes_at ty pm l fv fbs ⊣⊢ ⌜syn_pmeta x = pm⌝ ∗ vbytes_frz ty l x fbs.
  Proof.
    intros Hx. iSplit.
    - iIntros "(%x0 & %Hx0 & <- & B)". rewrite (vbytes_frz_fval ty l x0 x); [|by rewrite Hx Hx0].
      iFrame. iPureIntro. by eapply ty_pmeta_fval.
    - iIntros "[<- B]". iExists x. by iFrame.
  Qed.

  (** At the trivial state, the contents are the exact payload, whose value is at the
      metadata of the body, at a constant byte state. *)
  Lemma leaf_contents_triv {𝔄} κp (ty: type 𝔄) pm x vπ bπ d g tid l :
    leaf_contents κp ty pm PatLeaf (inl (PlaceIn x)) vπ bπ d g tid l ⊣⊢
    ⌜syn_pmeta x = pm⌝ ∗ ∃ fbs, ⌜∀ π, bπ π = fbs⌝ ∗ uniq_payload_at ty tid l x fbs d g.
  Proof.
    rewrite /leaf_contents /leaf_root_b /leaf_owned_lz /uniq_payload_at /=. iSplit.
    - iIntros "(%fv & [(%fbs & %Hb & B) %Hx] & Upd)".
      rewrite (rfbytes_at_vbytes_frz _ _ _ x); [|done]. iDestruct "B" as "[$ B]".
      iExists fbs. iFrame "B". iSplit; [done|]. iApply (guarded_upd_mono with "[] Upd").
      iIntros "[$ (%x' & _ & -> & Gho)] !>". done.
    - iIntros "[<- (%fbs & %Hb & B & Upd)]".
      iDestruct "B" as "[% (%R & %fv & B1 & %HB & B2)]". have Hfv: ty.(ty_fval) x = Some fv
        by destruct HB as (_ & _ & ?).
      iExists fv. iSplitL "B1 B2".
      { iSplit; [|done]. iExists fbs. iSplit; [done|]. iExists x. do 2 (iSplit; [done|]).
        iSplit; [done|]. iExists R, fv. by iFrame. }
      iApply (guarded_upd_mono with "[] Upd").
      iIntros "[$ Gho] !>". iExists x. by iFrame.
  Qed.

  (** At the trivial state, the body is the exact payload, at the bytes of the controller. *)
  Lemma uniq_gbody_triv_open_at {𝔄} κp (ty: type 𝔄) pm γ tid l x d g wπ :
    ghost_var γ (1/2) (lstate_triv x) -∗ ▷ uniq_gbody κp ty pm tid l (uniq_cell x d g γ) wπ -∗
    ◇ (⌜∀ π, (wπ π).1 = vπ x π⌝ ∗ ∃ fbs, ⌜∀ π, (wπ π).2.1 = fbs⌝ ∗
       ghost_var γ (1/2) (lstate_triv x) ∗
       ghost_var γ (1/2) (lstate_triv x) ∗ ▷ uniq_payload_at ty tid l x fbs d g).
  Proof.
    iIntros "Gh Body". rewrite uniq_gbody_cell.
    iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r) "(_ & >%Hw & >[%tπ Gh'] & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    rewrite leaf_contents_triv. iDestruct "Upd" as "[_ Upd]".
    iMod (bi.later_exist_except_0 with "Upd") as (fbs) "[>%Hb P]".
    iModIntro. iSplit. { iPureIntro. intros π. by apply (prfn_den_ok_inl_1 _ _ Hw). }
    iExists fbs. by iFrame.
  Qed.

  (** At the trivial state, the body is the payload. *)
  Lemma uniq_gbody_triv_open {𝔄} κp (ty: type 𝔄) pm γ tid l x d g wπ :
    ghost_var γ (1/2) (lstate_triv x) -∗ ▷ uniq_gbody κp ty pm tid l (uniq_cell x d g γ) wπ -∗
    ◇ (⌜∀ π, (wπ π).1 = vπ x π⌝ ∗ ghost_var γ (1/2) (lstate_triv x) ∗
       ghost_var γ (1/2) (lstate_triv x) ∗ ▷ uniq_payload ty tid l x d g).
  Proof.
    iIntros "Gh Body". iMod (uniq_gbody_triv_open_at with "Gh Body") as "($ & %fbs & _ & $ & $ & P)".
    iModIntro. iNext. by iApply uniq_payload_at_payload.
  Qed.

  Lemma uniq_gbody_triv_open' {𝔄} κp (ty: type 𝔄) pm γ tid l x d g wπ :
    ghost_var γ (1/2) (lstate_triv x) -∗ uniq_gbody κp ty pm tid l (uniq_cell x d g γ) wπ -∗
    ⌜∀ π, (wπ π).1 = vπ x π⌝ ∗ ∃ fbs, ⌜∀ π, (wπ π).2.1 = fbs⌝ ∗
      ghost_var γ (1/2) (lstate_triv x) ∗
      ghost_var γ (1/2) (lstate_triv x) ∗ uniq_payload_at ty tid l x fbs d g.
  Proof.
    iIntros "Gh Body". rewrite uniq_gbody_cell.
    iDestruct "Body" as (p r) "(_ & %Hw & [%tπ Gh'] & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & <-)%lstate_t_inj.
    rewrite leaf_contents_triv. iDestruct "Upd" as "[_ (%fbs & %Hb & P)]".
    iSplit. { iPureIntro. intros π. by apply (prfn_den_ok_inl_1 _ _ Hw). }
    iExists fbs. by iFrame.
  Qed.

  Lemma uniq_gbody_triv_close' {𝔄} κp (ty: type 𝔄) γ tid l x fbs d g wπ :
    (∀ π, (wπ π).1 = vπ x π) → (∀ π, (wπ π).2.1 = fbs) →
    ghost_var γ (1/2) (lstate_triv x) -∗ uniq_payload_at ty tid l x fbs d g -∗
    uniq_gbody κp ty (syn_pmeta x) tid l (uniq_cell x d g γ) wπ.
  Proof.
    iIntros (Hw Hb) "Gh P". rewrite uniq_gbody_cell.
    iExists PatLeaf, (inl (PlaceIn x)). iFrame "Gh". iSplit; [iApply pat_ok_leaf|].
    iSplit. { iPureIntro. apply prfn_den_ok_inl=> π. by rewrite Hw. }
    rewrite leaf_contents_triv. iSplit; [done|]. iExists fbs. by iFrame.
  Qed.

  Lemma uniq_gbody_triv_close {𝔄} κp (ty: type 𝔄) γ tid l x fbs d g wπ :
    (∀ π, (wπ π).1 = vπ x π) → (∀ π, (wπ π).2.1 = fbs) →
    ghost_var γ (1/2) (lstate_triv x) -∗ ▷ uniq_payload_at ty tid l x fbs d g -∗
    ▷ uniq_gbody κp ty (syn_pmeta x) tid l (uniq_cell x d g γ) wπ.
  Proof. iIntros (Hw Hb) "Gh P !>". by iApply (uniq_gbody_triv_close' with "Gh P"). Qed.

  (** Closing at the trivial state with a payload whose bytes are not known: the controller
      prophecy is the value with the bytes of the payload ([uniq_cellπ]), which are related to
      the value. *)
  Lemma uniq_gbody_triv_close_ex {𝔄} κp (ty: type 𝔄) γ tid l x d g d' g' γ' :
    ghost_var γ (1/2) (lstate_triv x) -∗ ▷ uniq_payload ty tid l x d g -∗
    ◇ ∃ fbs, ⌜∀ π, pbrel (vπ x π) fbs⌝ ∗
      ▷ uniq_gbody κp ty (syn_pmeta x) tid l (uniq_cell x d g γ) (uniq_cellπ x fbs d' g' γ').
  Proof.
    iIntros "Gh P". iMod (uniq_payload_ex_later with "P") as (fbs Hb) "P". iModIntro.
    iExists fbs. iSplit; [done|]. by iApply (uniq_gbody_triv_close with "Gh P").
  Qed.

  Lemma uniq_gbody_triv_iff {𝔄} κp (ty: type 𝔄) γ tid l x d g wπ :
    ghost_var γ (1/2) (lstate_triv x) ∗ uniq_gbody κp ty (syn_pmeta x) tid l (uniq_cell x d g γ) wπ ⊣⊢
    ⌜∀ π, (wπ π).1 = vπ x π⌝ ∗ ∃ fbs, ⌜∀ π, (wπ π).2.1 = fbs⌝ ∗ (ghost_var γ (1/2) (lstate_triv x) ∗
       ghost_var γ (1/2) (lstate_triv x) ∗ uniq_payload_at ty tid l x fbs d g).
  Proof.
    iSplit.
    - iIntros "[Gh Body]". by iDestruct (uniq_gbody_triv_open' with "Gh Body") as "($ & $)".
    - iIntros "(% & %fbs & % & $ & Gh & P)". by iApply (uniq_gbody_triv_close' with "Gh P").
  Qed.

  (** ** Accessors *)

  (** Open a unique borrow, keeping the index; closing may change the value
      and the depth. The payload is lazy, and so is the closing payload. *)
  Lemma uniq_body_acc_lazy {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l E G :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    uniq_body ty x ξi d g idx κ tid l -∗ G ={E}=∗
      ▷ uniq_payload ty tid l x d g ∗ ⧗1 ∗
      (∀ x1 d1 g1, ⌜syn_pmeta x1 = syn_pmeta x⌝ -∗ ▷ uniq_payload ty tid l x1 d1 g1 -∗ ⧗1
        ={↑Nllft}=∗ uniq_body ty x1 ξi d1 g1 idx κ tid l ∗ G).
  Proof.
    iIntros (??) "#LFT #UNIQ #Gk (%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor) G".
    iMod (proph_idx_bor_gen_acc_idx with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]";
      [done|].
    iMod (uniq_gbody_triv_open with "Gh Body") as "(_ & Gh & Gh' & P)".
    iModIntro. iFrame "P ⧗". iIntros (x1 d1 g1 Hpm) "P ⧗".
    iMod (ghost_var_update_halves (lstate_triv x1) with "Gh Gh'") as "[Gh Gh']".
    iMod (uniq_gbody_triv_close_ex _ _ _ _ _ _ _ _ d1 g1 γ with "Gh' P") as (fbs Hb) "Body".
    iMod ("Close" $! (uniq_cell x1 d1 g1 γ) (uniq_cellπ x1 fbs d1 g1 γ) with "[] [Body]")
      as "[Tok $]".
    { by iApply uniq_pc_upd_cellπ. }
    { by rewrite -Hpm. }
    iModIntro. iApply (uniq_body_from_parts with "Incl [Gh Tok] ⧗ [Bor]").
    - rewrite -(uniq_tokγ_retarget x1 x). iFrame.
    - by rewrite (uniq_persγ_retarget _ x1 x).
  Qed.

  (** As [uniq_body_acc_lazy], giving up the borrow when closing. *)
  Lemma uniq_body_acc_drop {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l E G :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    uniq_body ty x ξi d g idx κ tid l -∗ G ={E}=∗
      ▷ uniq_payload ty tid l x d g ∗ ⧗1 ∗
      (∀ x1 d1 g1, ⌜syn_pmeta x1 = syn_pmeta x⌝ -∗ ▷ uniq_payload ty tid l x1 d1 g1
        ={↑Nllft}=∗ G).
  Proof.
    iIntros (??) "#LFT #UNIQ #Gk (%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor) G".
    iMod (proph_idx_bor_gen_acc_idx with "LFT UNIQ Gk Tok Bor G") as (wπ) "[Body Close]";
      [done|].
    iMod (uniq_gbody_triv_open with "Gh Body") as "(_ & Gh & Gh' & P)".
    iModIntro. iFrame "P ⧗". iIntros (x1 d1 g1 Hpm) "P".
    iMod (ghost_var_update_halves (lstate_triv x1) with "Gh Gh'") as "[_ Gh']".
    iMod (uniq_gbody_triv_close_ex _ _ _ _ _ _ _ _ d1 g1 γ with "Gh' P") as (fbs Hb) "Body".
    iMod ("Close" $! (uniq_cell x1 d1 g1 γ) (uniq_cellπ x1 fbs d1 g1 γ) with "[] [Body]")
      as "[_ $]".
    { by iApply uniq_pc_upd_cellπ. }
    { by rewrite -Hpm. }
    done.
  Qed.

  (** As [uniq_body_acc_lazy], closing with a non-lazy payload. *)
  Lemma uniq_body_acc {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l E G :
    Timeless G → ↑Nllft ⊆ E →
    llft_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗
    uniq_body ty x ξi d g idx κ tid l -∗ G ={E}=∗
      ▷ uniq_payload ty tid l x d g ∗ ⧗1 ∗
      (∀ x1 d1 g1, ⌜syn_pmeta x1 = syn_pmeta x⌝ -∗
        ▷ (⧖(S d1 `max` g1) ∗ ty.(ty_gho_own) x1 d1 g1 tid ∗ rbytes ty x1 l) -∗ ⧗1
        ={↑Nllft}=∗ uniq_body ty x1 ξi d1 g1 idx κ tid l ∗ G).
  Proof.
    iIntros (??) "#LFT #UNIQ #Gk Body G".
    iMod (uniq_body_acc_lazy with "LFT UNIQ Gk Body G") as "(P & $ & Close)"; [done..|].
    iModIntro. iFrame "P".
    iIntros (x1 d1 g1 Hpm) "P ⧗". iApply ("Close" with "[//] [P] ⧗").
    by iApply uniq_payload_intro_later.
  Qed.

  (** Settling a borrow body, paying for the later of the payload with a program step. *)
  Lemma uniq_body_settle_step {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l E G :
    Timeless G → lazyE ⊆ E →
    llft_ctx -∗ (G &&{↑NllftG}&&> @[κ]) -∗ κ ⊑ ty_lft ty -∗
    uniq_body ty x ξi d g idx κ tid l -∗ G -∗ |={E}▷=>
      ⧖(S d `max` g) ∗ uniq_body ty x ξi d g idx κ tid l ∗ G.
  Proof.
    iIntros (? HE) "#LFT #Gk #In (%κp & %γ & #Incl & (Gh & Tok) & ⧗ & #Bor) G".
    have ?: ↑Nllft ⊆ E. { etrans; [|done]. rewrite /lazyE. set_solver. }
    iMod (fractional.frac_split_guard_in_half with "G Gk") as (γh) "[H1 [H2 [#Gh2 #Back]]]";
      [solve_ndisj|].
    iMod (proph_idx_bor_gen_acc_idx_keep with "LFT Gh2 Tok Bor H1") as (wπ) "[Body Close]";
      [done..|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(%Hw & %fbs & %Hb & Gh & Gh' & P)".
    iModIntro. iNext.
    iMod (uniq_payload_at_run with "[] H2 P") as "(H2 & #⧖ & Gho & Pt)"; [done| |].
    { iApply (guards_transitive with "Gh2 In"). }
    iMod (fupd_mask_mono with "(Close [Gh' Gho Pt])") as "[Tok H1]"; [done| |].
    { iApply (uniq_gbody_triv_close with "Gh'"); [done|done|].
      iApply uniq_payload_at_intro_later. iNext. iFrame "∗#". }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "⧖". iExists κp, γ. iFrame "∗#".
  Qed.

  (** ** Allocation and the lender *)

  (** What the lender of a unique borrow gets back: the controller and the body, at
      some state. *)
  Definition uniq_lender {𝔄} (κp: lft) (ty: type 𝔄) (x₀: ~~𝔄) (ξi: positive)
      (tid: thread_id) (l: thin_ptr) : iProp Σ :=
    ∃ c wπ, ⌜syn_pmeta c.1 = syn_pmeta x₀⌝ ∗ .PC[uniq_prvar x₀ ξi] c wπ ∗
      uniq_gbody κp ty (syn_pmeta x₀) tid l c wπ.

  (** Exact root bytes fix the metadata of the values of their fancy value, and are related to
      them. *)
  Lemma rfbytes_at_pure {𝔄} (ty: type 𝔄) pm l fv fbs :
    rfbytes_at ty pm l fv fbs -∗
    ⌜∀ x, ty.(ty_fval) x = Some fv → syn_pmeta x = pm ∧ ∀ π, pbrel (vπ x π) fbs⌝.
  Proof.
    iIntros "(%x0 & %Hx0 & %Hm & B)". iDestruct (vbytes_frz_pbrel with "B") as %Hp.
    iDestruct "B" as "[_ (%R & %fv' & _ & %HB & _)]". iPureIntro. intros x Hx. split.
    { rewrite -Hm. by eapply ty_pmeta_fval. }
    intros π. destruct HB as ((_ & fv'' & Hfv'' & Hr) & HR & _).
    rewrite Hx0 in Hfv''. injection Hfv'' as <-.
    apply (pbrel_repr R x fv); [done|by rewrite (ty_fval_eq ty)|].
    by rewrite (ty_vmty_eq ty) (ty_vmty_fval ty x x0 fv).
  Qed.

  (** Once [κp] has ended, the lender can force the exact bytes of what it got back, with the
      mask [lazyB] and without a guard: the contents are unblocked
      ([leaf_contents_unblock]); the ghost part is in a lazy update, where the joint
      equalizer of the value and the bytes of the controller is composed with the
      refinement and the byte state. *)
  Lemma uniq_lender_unblock {𝔄} κp (ty: type 𝔄) x₀ ξi tid l :
    llft_ctx -∗ proph_ctx -∗ [†κp] -∗ uniq_lender κp ty x₀ ξi tid l ={lazyB}=∗
    ∃ fv fbs, rfbytes_at ty (syn_pmeta x₀) l fv fbs ∗ guarded_upd lazyE @[ty_lft ty] (∃ x d g,
      ⌜ty.(ty_fval) x = Some fv⌝ ∗
      place_rfn_brel (PlaceGhost x₀ ξi) (PlaceGhostB x₀ ξi) x fbs ∗
      ⧖(S d `max` g) ∗ ty.(ty_gho_own) x d g tid).
  Proof.
    iIntros "#LFT #PROPH #†κ (%c & %wπ & %Hc & Pc & Body)".
    iEval (rewrite /uniq_gbody) in "Body".
    iDestruct "Body" as (p r) "(#Ok & %Hw & _ & C)".
    iMod (leaf_contents_unblock with "LFT Ok †κ C") as (fv fbs) "[B Upd]".
    iDestruct (rfbytes_at_pure with "B") as %Hb.
    iModIntro. iExists fv, fbs. iFrame "B".
    iApply (guarded_upd_mono with "[Pc] Upd").
    iIntros "(%d' & %g' & ⧖ & %x & %Hx & Rel & Gho) !>". iExists x, d', g'.
    iFrame "⧖ Gho". iSplit; [done|]. destruct (Hb x Hx) as [Hm Hp].
    iDestruct (place_rfn_brel_eqz with "Rel") as "Eqz". iNext.
    iApply place_ghost_brel_eqz.
    { apply (pbrel_vbsize (vπ x inhabitant)); [|apply Hp].
      rewrite sem_pmeta_vπ; first [exact Hm|symmetry; exact Hm|congruence]. }
    iApply (uniq_ctrl_eqz with "PROPH [] Pc").
    { iApply proph_obs_true=> π. rewrite sem_pmeta_vπ Hc -Hm. split; [done|apply Hp]. }
    iApply (proph_eqz_eq with "Eqz"); [|done]. fun_ext=> π /=. by rewrite (prfn_place_v_ok _ _ Hw).
  Qed.

  Lemma cbrel_inh_pbrel {𝔄} (x: ~~𝔄) fbs : (∀ π, pbrel (vπ x π) fbs) → cbrel_inh (𝔄:=𝔄) (syn_pmeta x).
  Proof.
    intros Hb. exists (vπ x (@inhabitant _ proph_asn_inhabited)), fbs. split; [|apply Hb].
    apply sem_pmeta_vπ.
  Qed.

  (** The byte constraint of an integer type is inhabited at any value: the bytes of any
      integer in range (e.g. [0]). It is the side condition of [uniq_own_future_fbytes]
      ([typing/uniq_bor.v]) at an integer type. *)
  Lemma cbrel_inh_int it z (x: ~~(intₛ it)) :
    int_in_range it z → cbrel_inh (𝔄:=intₛ it) (syn_pmeta x).
  Proof.
    intros Hz. exists z, (inr <$> encode_int it z).
    split; [by rewrite syn_pmeta_sized // sem_pmeta_sized|by apply pbrel_int].
  Qed.

  Lemma alloc_uniq_body
      {𝔄} (ty: type 𝔄) (x: ~~ 𝔄) (d: nat) (g: nat)
      (κ: lft) (tid: thread_id) (l: thin_ptr) E
   :
    (↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E) →
    ⊢ llft_ctx -∗
      proph_ctx -∗
      uniq_ctx -∗ ⧖(S d `max` g) -∗
      (▷ ty.(ty_gho_own) x d g tid) -∗
      rbytes ty x l -∗
      ⧗1
      ={E}=∗
      ∃ ξi ζi idx,
        let ξ := uniq_prvar x ξi in
        let ζ := PrVar (at_thin_ptrₛ 𝔄 ↾ prval_to_inh (@vπ (at_thin_ptrₛ 𝔄) (l, x))) ζi in
        uniq_body ty x ξi d g idx κ tid l ∗
        ⟨π, π ζ = (l, (π ξ).1)⟩ ∗
        ([†κ] ={↑Nllft}=∗ ▷ uniq_lender κ ty x ξi tid l).
  Proof.
    intros Hmask. iIntros "#LFT #PROPH #UNIQ #⧖ gho pt ⧗".
    iMod (ghost_var_alloc (lstate_triv x)) as (γ) "[Gh Gh']".
    iEval (rewrite /rbytes vbytes_own_frz) in "pt". iDestruct "pt" as (fbs) "pt".
    iDestruct (vbytes_frz_pbrel with "pt") as %Hb.
    iMod (proph_loan_intro (uniq_cell_tyi x) E (uniq_cell x d g γ) with "PROPH UNIQ")
      as (ξi) "Loan"; [apply pc_cstr_uniq_inh, (cbrel_inh_pbrel x fbs Hb)|set_solver|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cξ]".
    set ξ := uniq_prvar x ξi.
    set ζ𝔄i := (at_thin_ptrₛ 𝔄 ↾ prval_to_inh (@vπ (at_thin_ptrₛ 𝔄) (l, x))).
    iMod (proph_intro ζ𝔄i ∅ with "PROPH") as (ζi) "(_ & ζtok & #ζC)"; [set_solver|].
    set ζ := PrVar ζ𝔄i ζi.
    iDestruct (proph_loan_tok with "Loan") as "[ξtok ToLoan]".
    iMod (proph_resolve_toks _ ζ (λ π, (l, (π ξ).1)) [ξ] with "PROPH ζC [] ζtok [ξtok]")
      as "[ζObs ξtok]".
    { set_solver. }
    { apply (proph_dep_constr (λ a, (l, a.1)) (λ π, π ξ)). apply proph_dep_one. }
    { by iApply proph_obs_true. }
    { rewrite big_sepL_singleton. iFrame "ξtok". }
    rewrite big_sepL_singleton.
    iDestruct ("ToLoan" with "ξtok") as "Loan".
    iMod (proph_loan_borrow_gen_pc E κ ξ (uniq_cell x d g γ) (uniq_cellπ x fbs d g γ)
      (uniq_gbody κ ty (syn_pmeta x) tid l) with "LFT UNIQ [] Loan [Gh' gho pt]") as (idx) "(Tok & #Bor & Back)";
      [set_solver| | |].
    { iApply proph_obs_true=> π. by apply pc_cstr_cellπ. }
    { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Gh'"); [by intros|by intros|].
      iApply uniq_payload_at_intro_later. iNext. iFrame "∗#". }
    iModIntro. iExists ξi, ζi, idx. iFrame "ζObs". iSplitL "Gh Tok ⧗".
    { iExists κ, γ. iFrame "∗#". iApply guards_refl. }
    iIntros "†κ". iMod ("Back" with "†κ") as "Back".
    iMod (bi.later_exist_except_0 with "Back") as (c) "Back".
    iMod (bi.later_exist_except_0 with "Back") as (wπ) "[>Pc Body]".
    iDestruct (proph_ctrl_cstr_agree with "Cξ Pc") as "(Pc & %Eq & _)".
    apply pc_cstr_inj in Eq. iModIntro. iNext. iExists c, wπ. iFrame. done.
  Qed.

  (** ** Basically dead lifetimes *)

  (** ** Resolution *)

  (** Resolving a unique borrow to its current value: freeze the borrow (at the
      trivial state), share the payload with [ty_share], and get the prophecy tokens
      from the sharing predicate by [ty_shr_guard_proph]. The sharing predicate of the
      payload and a guard of its points-to remain, as well as the persistent predicate.
      The later credits come from the time receipts. *)
  Lemma resolve_uniq_body {𝔄} (ty: type 𝔄) x ξi d g idx κ tid l E L G F :
    Timeless G →
    lctx_lft_alive E L κ → ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ F →
    ty_vvalid ty l x →
    llft_ctx -∗ lcnt_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ κ ⊑ ty_lft ty -∗ elctx_interp E -∗
    (G &&{↑NllftG}&&> llctx_interp L) -∗
    G -∗ ⧖(S d `max` g) -∗
    uniq_body ty x ξi d g idx κ tid l ={F}=∗
      ⟨π, (π (uniq_prvar x ξi)).1 = (vπ x π)⟩ ∗ G ∗
      ty.(ty_shr) κ x d g tid ∗ vbytes_shr κ 1 ty l x ∗
      ty.(ty_gho_pers) x d g tid.
  Proof.
    intro Ti.
    iIntros (Alv ? Hvl) "#LFT #LCNT #PROPH #UNIQ #TIME #In E #Guard G #⧖".
    iIntros "(%κp & %γ & _ & (Gh & Tok) & ⧗ & #IBor) /=".
    leaf_open "Guard" with "G" as "[L Back]". { solve_ndisj. }
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iMod ("Back" with "L") as "G".
    iDestruct (guards_transitive with "Guard Alv") as "#Guard_K".
    iMod (proph_idx_bor_gen_resolve_share F κ (uniq_prvar x ξi) (uniq_cell x d g γ) idx _
      (λ wπ0, ghost_var γ (1/2) (lstate_triv x) ∗
        uniq_payload_at ty tid l x (wπ0 (@inhabitant _ proph_asn_inhabited)).2.1 d g)%I
      (ty.(ty_shr) κ x d g tid ∗ vbytes_shr κ 1 ty l x ∗
        ty.(ty_gho_pers) x d g tid)%I
      (λ wπ0, ∃ fbs, wπ0 = uniq_cellπ x fbs d g γ) G
      (0 + (d+1)*(g+1)) with "LFT PROPH UNIQ Guard_K [Gh] [⧗] G Tok IBor")
      as (wπ0 Hw0) "(#Obs & $ & $)".
    { solve_ndisj. }
    { iIntros (wπ) "Body".
      iMod (uniq_gbody_triv_open_at with "Gh Body") as "(_ & %fbs & _ & _ & Gh & P)".
      iDestruct "P" as "[>B U]". iDestruct (vbytes_frz_pbrel with "B") as %Hb.
      iModIntro. iExists (uniq_cellπ x fbs d g γ).
      iSplit; [iPureIntro; by eexists|].
      iSplitR; [iApply proph_obs_true=> π; by apply pc_cstr_cellπ|].
      iSplitL "Gh B U"; [iNext; by iFrame|].
      iIntros "!> [Gh P]".
      iApply (uniq_gbody_triv_close' _ _ _ _ _ _ fbs with "Gh P"); by intros. }
    { iIntros (wπ0' W [fbs ->] HW) "#Wκ W Bor".
      iMod (llftl_sep_split with "LFT Bor") as "[_ Bor]"; [solve_ndisj|].
      rewrite /uniq_payload_at.
      iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖") as "[_ £]";
        first by solve_ndisj.
      iDestruct (lc_weaken (1 + 1 + d + d*(g+2) + (0 + (d+1)*(g+1))) with "£") as "£".
      { unfold advance_credits. nia. }
      iDestruct "£" as "[[[[£f £1] £d] £k] $]".
      (* Run the lazy update of the payload inside the borrow. *)
      iMod (llftl_sep_split with "LFT Bor") as "[Pt Bor]"; [solve_ndisj|].
      iMod (llftl_bor_guarded_upd with "LFT Wκ In W £f Bor") as "[Bor W]";
        [solve_ndisj|rewrite /lazyE; solve_ndisj|].
      iMod (llftl_sep_split with "LFT Bor") as "[_ Gho]"; [solve_ndisj|].
      iMod (llftl_bor_guard with "LFT Pt") as "#GPt"; [solve_ndisj|].
      iAssert (vbytes_grd (@[κ]) (↑NllftG) 1 ty l x) as "VS"; [iSplit; [done|]; by iExists _|].
      iFrame "VS".
      (* The persistent predicate of the contents, for [ty_share]. *)
      iMod (llftl_bor_guarded_extract _ _ _ _ (ty.(ty_gho_pers) x d g tid)
        with "LFT Wκ W Gho []") as "(W & Gho & Pers)";
        [solve_ndisj| |].
      { iIntros "!> Gho". iApply (ty_gho_pers_impl with "Gho"). }
      iMod (lc_fupd_elim_later with "£1 Pers") as "#Pers'".
      iMod (ty_share with "LFT In Pers' Wκ W Gho") as "Upd"; [solve_ndisj|].
      iMod (lc_step_fupdN_elim_later with "£d Upd") as ">[$ #Shr]". iFrame "Shr Pers'".
      iDestruct (ty_shr_guard_proph ty κ x 0 d g tid W with "LFT In Shr") as "X".
      iMod (lc_fupd_elim_laterN with "£k X") as "X'".
      iDestruct ("X'" with "[]") as (wπ ζl Hdep) "[#Ow #Gs]".
      { by iApply lguards_weaken_later; [|iFrame "Wκ"]; lia. }
      iModIntro. iExists (λ π, (wπ π, (uniq_cellπ x fbs d g γ π).2)), ζl. iSplit.
      { iPureIntro. by apply (proph_dep_constr (λ a, (a, (fbs, (uniq_cell x d g γ).2.2)))). }
      iSplit; [iApply (proph_obs_impl with "Ow")=> π Hπ; by rewrite /uniq_cellπ /= Hπ|].
      iIntros (ζ Hζ). by iApply (big_sepL_elem_of with "Gs"). }
    destruct Hw0 as [fbs ->].
    iModIntro. iApply (proph_obs_impl with "Obs")=> π ->. done.
  Qed.

  (** ** Changing the type and lifetime *)

  Lemma ofty_gho_iff {𝔄} (ty ty': type 𝔄) m lr fv d g tid :
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) x d g tid) -∗
    ofty_gho m ty lr fv d g tid -∗ ofty_gho m ty' lr fv d g tid.
  Proof.
    iIntros "#EqOwn (%x & %Hx & Rel & Gho)". iExists x. rewrite (ty_fval_same ty' ty).
    iFrame "Rel". iSplit; [done|]. iNext. by iApply "EqOwn".
  Qed.

  Lemma ofty_gho_b_iff {𝔄} (ty ty': type 𝔄) m lr bπ fv fbs d g tid :
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) x d g tid) -∗
    ofty_gho_b m ty lr bπ fv fbs d g tid -∗ ofty_gho_b m ty' lr bπ fv fbs d g tid.
  Proof.
    iIntros "#EqOwn (%x & %Hx & Rel & Gho)". iExists x. rewrite (ty_fval_same ty' ty).
    iFrame "Rel". iSplit; [done|]. iNext. by iApply "EqOwn".
  Qed.

  Lemma uniq_blocked_root_iff {𝔄} (ty ty': type 𝔄) pm α lr bπ tid l :
    ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) x d g tid) -∗
    uniq_blocked_root ty pm α lr bπ tid l -∗ uniq_blocked_root ty' pm α lr bπ tid l.
  Proof.
    iIntros "#[_ Incl'] #EqOwn [#Ob L]". iFrame "Ob". iIntros "†α".
    iMod ("L" with "†α") as (fv fbs) "[B Upd]". iModIntro.
    iExists fv, fbs. rewrite (rfbytes_at_same ty ty'). iFrame "B".
    iApply (guarded_upd_weaken with "Incl'"). iApply (guarded_upd_mono with "[] Upd").
    iIntros "(%d' & %g' & ⧖ & O) !>". iExists d', g'. iFrame "⧖".
    by iApply (ofty_gho_b_iff with "EqOwn O").
  Qed.

  Lemma leaf_contents_iff {𝔄} κp (ty ty': type 𝔄) pm p r vπ bπ d g tid l :
    ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) x d g tid) -∗
    leaf_contents κp ty pm p r vπ bπ d g tid l -∗ leaf_contents κp ty' pm p r vπ bπ d g tid l.
  Proof.
    iIntros "#[Incl Incl'] #EqOwn (%fv & B & Upd)". iExists fv.
    rewrite /leaf_root_b /leaf_owned_lz.
    destruct (norm_pat κp p r) as [|α| | | | | | ];
      try (iDestruct "B" as "[B %Hlr]"; setoid_rewrite (rfbytes_at_same ty ty'); iFrame "B";
        iSplit; [iPureIntro; destruct (prfn_place_v r vπ); rewrite /lr_fval //;
          by rewrite (ty_fval_same ty' ty)|];
        iApply (guarded_upd_weaken with "Incl'"); iApply (guarded_upd_mono with "[] Upd");
        iIntros "[$ O] !>"; by iApply (ofty_gho_iff with "EqOwn O")).
    iSplitL; [|done]. iApply (uniq_blocked_root_iff with "[] EqOwn B"). by iSplit.
  Qed.

  Lemma uniq_gbody_iff {𝔄} κp (ty ty': type 𝔄) pm tid l c wπ :
    ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d g tid, ty.(ty_gho_own) x d g tid ↔ ty'.(ty_gho_own) x d g tid) -∗
    uniq_gbody κp ty pm tid l c wπ -∗ uniq_gbody κp ty' pm tid l c wπ.
  Proof.
    iIntros "#Lfts #EqOwn". rewrite /uniq_gbody.
    iIntros "(%p & %r & $ & $ & $ & C)". iApply (leaf_contents_iff with "Lfts EqOwn C").
  Qed.

  Lemma incl_uniq_persγ {𝔄} (ty ty': type 𝔄) x ξi idx κ κ' κp tid l :
    κ' ⊑ κ -∗ ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d tid vl, ty.(ty_gho_own) x d tid vl ↔ ty'.(ty_gho_own) x d tid vl) -∗
    uniq_persγ ty x ξi idx κ κp tid l -∗ uniq_persγ ty' x ξi idx κ' κp tid l.
  Proof.
    iIntros "#InLft #Lfts #EqOwn Pc".
    iApply (proph_idx_bor_gen_shorten with "InLft [] Pc").
    iIntros "!> !>" (c wπ). iSplit; iIntros "B".
    - iApply (uniq_gbody_iff with "Lfts EqOwn B").
    - iDestruct "Lfts" as "[L1 L2]".
      iApply (uniq_gbody_iff with "[] [] B"); [by iSplit|].
      iIntros "!>" (????). iSplit; iIntros "H"; by iApply "EqOwn".
  Qed.

  Lemma incl_uniq_body_pers_component {𝔄} (ty ty': type 𝔄) x ξi d g idx κ κ' tid l :
    κ' ⊑ κ -∗ ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d tid vl, ty.(ty_gho_own) x d tid vl ↔ ty'.(ty_gho_own) x d tid vl) -∗
    uniq_body_pers_component ty x ξi d g idx κ tid l -∗ uniq_body_pers_component ty' x ξi d g idx κ' tid l.
  Proof.
    iIntros "#InLft #Lfts #EqOwn (%κp & #Incl & Pc)".
    iExists κp. iSplit; [iApply (llftl_incl_trans with "InLft Incl")|].
    by iApply (incl_uniq_persγ with "InLft Lfts EqOwn Pc").
  Qed.

  Lemma incl_uniq_body {𝔄} (ty ty': type 𝔄) x ξi d g idx κ κ' tid l :
    κ' ⊑ κ -∗ ty_lft ty ≡ₗ ty_lft ty' -∗
    □ (∀x d tid vl, ty.(ty_gho_own) x d tid vl ↔ ty'.(ty_gho_own) x d tid vl) -∗
    uniq_body ty x ξi d g idx κ tid l -∗ uniq_body ty' x ξi d g idx κ' tid l.
  Proof.
    iIntros "#InLft #Lfts #EqOwn (%κp & %γ & #Incl & Tok & ⧗ & Pc)".
    iExists κp, γ. iFrame "Tok ⧗".
    iSplit; [iApply (llftl_incl_trans with "InLft Incl")|].
    by iApply (incl_uniq_persγ with "InLft Lfts EqOwn Pc").
  Qed.

  (** ** Rebodying at [static], changing the thread id *)

  (** ** Transforming the borrowed contents *)

  (** The constraint of a unique borrow at an inhabited metadata, as an observation of the byte
      relation. *)
  Lemma uniq_constr_brel {𝔄} (x₀: ~~𝔄) ζi (c: ~~ (uniq_cellₛ 𝔄)) :
    cbrel_inh (𝔄:=𝔄) (syn_pmeta c.1) →
    proph_constr (uniq_prvar x₀ ζi) (pc_cstr c) -∗
    ⟨π, pbrel (π (uniq_prvar x₀ ζi)).1 (π (uniq_prvar x₀ ζi)).2.1⟩.
  Proof.
    iIntros (Hi) "C". iDestruct (proph_constr_obs with "C") as "O".
    iApply (proph_obs_impl with "O")=> π ?. by eapply pc_cstr_brel.
  Qed.

  (** The same at the normalized byte prophecy ([PlaceGhostB]) of a variable of a value of the
      metadata of the constraint. *)
  Lemma uniq_constr_brelb {𝔄} (x₀: ~~𝔄) ζi (c: ~~ (uniq_cellₛ 𝔄)) :
    cbrel_inh (𝔄:=𝔄) (syn_pmeta c.1) → syn_pmeta c.1 = syn_pmeta x₀ →
    proph_constr (uniq_prvar x₀ ζi) (pc_cstr c) -∗
    ⟨π, pbrel (π (uniq_prvar x₀ ζi)).1 (PlaceGhostB x₀ ζi π)⟩.
  Proof.
    iIntros (Hi Hm) "C". iDestruct (proph_constr_obs with "C") as "O".
    iApply (proph_obs_impl with "O")=> π Hc. have Hp := pc_cstr_brel _ _ Hc Hi.
    rewrite /PlaceGhostB fit_length //. apply (pbrel_vbsize _ _ _ ltac:(etrans; [apply (pc_cstr_uniq_meta _ _ Hc)|exact Hm]) Hp).
  Qed.

  (** The old body of a transformed unique borrow, from the final contents of the new
      borrow [ζ] (with its controller): the old body gets a state that refines [uπ],
      whose value is [fp] of the value and the bytes of [ζ] and whose bytes are [fb] of the
      bytes of [ζ]. The old body is blocked at [κp], the pattern lifetime of both borrows:
      once [κp] is dead, the new contents are unblocked ([leaf_contents_unblock]), their
      exact bytes [fbs'] are mapped with [BackB] (mask [lazyB], with a residue [RB fbs']),
      and their ghost part, in a lazy update, with [BackG] (the receipt is bumped with
      [Bump]); the old value is [fv] of the new value and of [fbs']. The byte relation of
      the old byte state comes from the constraint of [ζ] (at an inhabited metadata)
      through [fp] and [fb] ([Hfb]).

      [fp] need not be injective: the relation of the old refinement is obtained from that
      of the new one through [fp] ([proph_eqz_constr_refl]), which only needs a left inverse
      of [fp] on the values of the prophecy of the final value [y1] of the new borrow
      ([∃ gp, ∀ π, gp (fp (vπ y1 π) fbs1) = vπ y1 π]); [BackG] provides it. A map that is
      only injective on the values of [vπ y1] has one (e.g. the map from the lists of a fixed
      length [n] to the arrays of length [n], with the map from the arrays to the lists). For the same reason, the commutation of [fv] and [fp] with the
      prophecies is only needed at the final value [y1] ([BackG] gives it too): a map
      that needs a default for the lists of other lengths commutes at [y1] only. The old
      value may depend on the depths [d1], [g1] at which [y1] is owned (the value of a trait
      object records them). *)
  Lemma uniq_gbody_map_dep {𝔄 𝔅} E κp (ty: type 𝔄) pm (ty': type 𝔅) pm' γ
      (fv: ~~𝔅 → list fbyte → nat → nat → ~~𝔄) (fp: 𝔅 → list fbyte → 𝔄) (fb: list fbyte → list fbyte)
      (h: nat → nat → nat * nat) (y₀: ~~𝔅) ζi tid l l'
      (y: ~~ (uniq_cellₛ 𝔅)) (wζ: proph (uniq_cellₛ 𝔅)) (uπ: proph (uniq_cellₛ 𝔄)) (s: ltype_state)
      (RB: list fbyte → FValue → FValue → iProp Σ) :
    (∀ π, (uπ π).1 = fp (π (uniq_prvar y₀ ζi)).1 (π (uniq_prvar y₀ ζi)).2.1 ∧
      (uπ π).2.1 = fb ((π (uniq_prvar y₀ ζi)).2.1)) → syn_pmeta y.1 = pm' →
    (∀ v bs, sem_pmeta v = pm' → pbrel v bs → pbrel (fp v bs) (fb bs)) → cbrel_inh (𝔄:=𝔅) pm' →
    llft_ctx -∗ proph_ctx -∗ ty_lft ty ⊑ ty_lft ty' -∗
    ghost_var γ (1/2) s -∗ ghost_var γ (1/2) s -∗
    (∀ d1 g1, ⧖(S d1 `max` g1) ={lazyE}=∗ ⧖(S (h d1 g1).1 `max` (h d1 g1).2)) -∗
    (∀ w' fbs', rfbytes_at ty' pm' l' w' fbs' ={lazyB}=∗ ∃ w, rfbytes_at ty pm l w (fb fbs') ∗ RB fbs' w' w) -∗
    (∀ y1 fbs1 d1 g1 w' w, ⌜ty'.(ty_fval) y1 = Some w'⌝ -∗ ⌜syn_pmeta y1 = pm'⌝ -∗ RB fbs1 w' w -∗
       ty_gho_own ty' y1 d1 g1 tid ={lazyE}=∗
       ⌜ty.(ty_fval) (fv y1 fbs1 d1 g1) = Some w⌝ ∗
       ⌜∀ π, vπ (fv y1 fbs1 d1 g1) π = fp (vπ y1 π) fbs1⌝ ∗
       ⌜∃ gp, ∀ π, gp (fp (vπ y1 π) fbs1) = vπ y1 π⌝ ∗
       ty_gho_own ty (fv y1 fbs1 d1 g1) (h d1 g1).1 (h d1 g1).2 tid) -∗
    ▷ .PC[uniq_prvar y₀ ζi] y wζ -∗ ▷ uniq_gbody κp ty' pm' tid l' y wζ ={E}=∗
    ▷ uniq_gbody κp ty pm tid l
      (uniq_cell (fv y.1 [] (cell_d y) (cell_g y)) (cell_d y) (cell_g y) γ) uπ.
  Proof.
    iIntros (Hu Hym Hfb Hinh) "#LFT #PROPH #Incl Gh Gh' Bump BackB BackG >Pc Body".
    iDestruct (proph_ctrl_cstr with "Pc") as "(Pc & #Cζ & _)".
    iDestruct (uniq_constr_brel with "Cζ") as "#Oζ"; [by rewrite Hym|].
    iEval (rewrite /uniq_gbody) in "Body".
    iMod (bi.later_exist_except_0 with "Body") as (p) "Body".
    iMod (bi.later_exist_except_0 with "Body") as (r) "(#Ok & >%Hw0 & _ & C)".
    set lrn := prfn_place_v r (λ π, (wζ π).1).
    have Hw: ∀ π, (wζ π).1 = place_rfn_den lrn π. { intros π. by rewrite /lrn (prfn_place_v_ok _ _ Hw0). }
    set d1 := cell_d y. set g1 := cell_g y.
    set lr_old : place_rfn 𝔄 := PlaceProph (fv y.1 [] d1 g1)
      (λ π, fp (π (uniq_prvar y₀ ζi)).1 (π (uniq_prvar y₀ ζi)).2.1)
      (λ π, fb ((π (uniq_prvar y₀ ζi)).2.1)).
    set r_old : prfn 𝔄 := inl lr_old.
    (* The joint relation of the old refinement, from that of the new one. *)
    iAssert (∀ c x fbs' d2 g2, ⌜∀ π, vπ (fv x fbs' d2 g2) π = fp (vπ x π) fbs'⌝ -∗
      ⌜∃ gp, ∀ π, gp (fp (vπ x π) fbs') = vπ x π⌝ -∗
      ⌜syn_pmeta x = syn_pmeta c.1⌝ -∗ ⌜∀ π, pbrel (vπ x π) fbs'⌝ -∗
      .PC[uniq_prvar y₀ ζi] c wζ -∗
      (place_rfn_brel lrn (λ π, (wζ π).2.1) x fbs' -∗
        place_rfn_brel lr_old (λ π, (uπ π).2.1) (fv x fbs' d2 g2) (fb fbs')))%I as "Rel".
    { iIntros (c x fbs' d2 g2 Hcomm [gp Hgp] Hm Hb) "Pc Rel". iDestruct (place_rfn_brel_eqz with "Rel") as "Eqz".
      rewrite /place_rfn_brel. iNext.
      iDestruct (uniq_ctrl_eqz _ _ _ _ (vπ x) (λ _, fbs') with "PROPH [] Pc [Eqz]") as "Eqz".
      { iApply proph_obs_true=> π. rewrite sem_pmeta_vπ. done. }
      { iApply (proph_eqz_eq with "Eqz"); [|done]. fun_ext=>π /=. by rewrite Hw. }
      iDestruct (proph_eqz_constr_refl (λ ab: 𝔅 * list fbyte, (fp ab.1 ab.2, fb ab.2))
        (λ q, (gp q.1, fbs')) with "Eqz") as "Eqz".
      { intros π. by rewrite /= Hgp. }
      iApply (proph_eqz_eq with "Eqz"); fun_ext=>π /=; [by rewrite !(proj2 (Hu π)) /lr_old|].
      by rewrite Hcomm. }
    iMod (ghost_var_update_halves (lstate (PatUniqBlocked κp) r_old) with "Gh Gh'") as "[Gh _]".
    iModIntro. iNext. rewrite uniq_gbody_cell.
    iExists (PatUniqBlocked κp), r_old. iFrame "Gh". iSplit; [iApply pat_ok_uniq_blocked; iApply guards_refl|].
    iSplit. { iPureIntro. apply prfn_den_ok_inl=> π. by rewrite (proj1 (Hu π)) /r_old. }
    iExists inhabitant. rewrite /leaf_root_b /leaf_owned_lz /=. iSplitL; [|done].
    iSplitR. { iDestruct (proph_constr_obs with "Cζ") as "Mζ". iCombine "Oζ Mζ" as "O".
      iApply (proph_obs_impl with "O")=> π [Hp Hm]. rewrite (proj2 (Hu π)). apply Hfb; [|done].
      rewrite -Hym. by eapply pc_cstr_uniq_meta. }
    iIntros "#†κ". iMod (leaf_contents_unblock with "LFT Ok †κ C") as (w' fbs') "[B Upd]".
    iDestruct (rfbytes_at_pure with "B") as %Hb.
    iMod ("BackB" with "B") as (w) "[B RB]". iModIntro. iExists w, (fb fbs').
    iFrame "B".
    iApply (guarded_upd_weaken with "Incl").
    iApply (guarded_upd_mono with "[Bump BackG RB Pc] Upd").
    iIntros "(%d2 & %g2 & ⧖2 & %x & %Hx & R & Gho)".
    destruct (Hb x Hx) as [Hm Hbx].
    iMod ("BackG" with "[//] [//] RB Gho") as "(%Hx' & %Hcomm & %Hdep & Gho)".
    iMod ("Bump" with "⧖2") as "⧖2".
    iModIntro. iExists (h d2 g2).1, (h d2 g2).2. iFrame "⧖2".
    iExists (fv x fbs' d2 g2). iFrame "Gho". iSplit; [done|].
    iApply ("Rel" with "[//] [//] [] [//] Pc R"). iPureIntro. by rewrite Hm Hym.
  Qed.

  (** The value of the prophecy variable of a unique borrow does not depend on the current
      value in its type. *)
  Lemma uniq_prvar_val_irrel {𝔄} (x x': ~~𝔄) ξi (π: proph_asn) :
    π (uniq_prvar x ξi) = π (uniq_prvar x' ξi).
  Proof.
    rewrite /uniq_prvar /uniq_cell_tyi.
    generalize (to_inh_syn_type (uniq_cell_dflt (vπ x inhabitant))) as p.
    generalize (to_inh_syn_type (uniq_cell_dflt (vπ x' inhabitant))) as p'.
    intros p' p. by rewrite (proof_irrel p p').
  Qed.

  (** Replace a unique borrow by a fresh one at another type and location, given a way
      to transform the payload (which is given a guard for [κ]); the transformation
      chooses the current value [x'] of the new borrow (at the metadata [pm'], with a
      resource [R x'] for the caller), and provides a way back for the contents (and their
      receipts): for the exact bytes (with the mask [lazyB], the byte map [fb] and a residue
      [RB], which may depend on the final bytes of the new borrow) and for the ghost part.
      The old prophecy variable is resolved to [fp] of the value and of the bytes, and to
      [fb] of the bytes, of the new one ([fp] and [fb] keep the byte relation, [Hfb], and
      the metadata of the old borrow, [Hfpm]; so does [fv], [Hfvm]). [x'0] is any value of
      the new type (the type of the new prophecy variable does not depend on it).

      The borrow at [κ] over [𝔄] is given up and replaced by the fresh borrow at [κ] over [𝔅]
      (the old one gets the final contents of the new one back, see [uniq_gbody_map_dep]).
      [fp] need not be injective: the ghost part of the way back gives the dependency fact
      of [uniq_gbody_map_dep] for the final value of the new borrow. *)
  Lemma uniq_body_transform_gen {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅) x (x'0: ~~𝔅) pm' d g ξi ξidx
    κ tid l l' E G
    (fv: ~~𝔅 → list fbyte → nat → nat → ~~𝔄) (fp: 𝔅 → list fbyte → 𝔄) (fb: list fbyte → list fbyte)
    (h: nat → nat → nat * nat) (RB: list fbyte → FValue → FValue → iProp Σ) (R: ~~𝔅 → iProp Σ)
    :
      Timeless G →
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      (∀ v bs, sem_pmeta v = pm' → pbrel v bs → pbrel (fp v bs) (fb bs)) →
      (∀ v bs, sem_pmeta v = pm' → sem_pmeta (fp v bs) = syn_pmeta x) →
      (∀ y bs d1 g1, syn_pmeta y = pm' → syn_pmeta (fv y bs d1 g1) = syn_pmeta x) →
      llft_ctx -∗
      proph_ctx -∗
      uniq_ctx -∗
      ty_lft ty ⊑ ty_lft ty' -∗
      (∀ G', ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
        ▷ uniq_payload ty tid l x d g ={E}=∗ ∃ x',
        G' ∗ ⌜syn_pmeta x' = pm'⌝ ∗ R x' ∗ ▷ uniq_payload ty' tid l' x' d g ∗
        (∀ d1 g1, ⧖(S d1 `max` g1) ={lazyE}=∗ ⧖(S (h d1 g1).1 `max` (h d1 g1).2)) ∗
        (∀ w' fbs', rfbytes_at ty' pm' l' w' fbs' ={lazyB}=∗
          ∃ w, rfbytes_at ty (syn_pmeta x) l w (fb fbs') ∗ RB fbs' w' w) ∗
        (∀ y1 fbs1 d1 g1 w' w, ⌜ty'.(ty_fval) y1 = Some w'⌝ -∗ ⌜syn_pmeta y1 = pm'⌝ -∗
          RB fbs1 w' w -∗ ty_gho_own ty' y1 d1 g1 tid ={lazyE}=∗
          ⌜ty.(ty_fval) (fv y1 fbs1 d1 g1) = Some w⌝ ∗
          ⌜∀ π, vπ (fv y1 fbs1 d1 g1) π = fp (vπ y1 π) fbs1⌝ ∗
          ⌜∃ gp, ∀ π, gp (fp (vπ y1 π) fbs1) = vπ y1 π⌝ ∗
          ty_gho_own ty (fv y1 fbs1 d1 g1) (h d1 g1).1 (h d1 g1).2 tid)) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗
      G -∗
      uniq_body ty x ξi d g ξidx κ tid l
      ={E}=∗ ∃ x' ζi ζidx, R x' ∗ ⌜syn_pmeta x' = pm'⌝ ∗
      ⟨π, (π (uniq_prvar x ξi)).1 = fp (π (uniq_prvar x' ζi)).1 (π (uniq_prvar x' ζi)).2.1⟩ ∗
      ⟨π, sem_pmeta (π (uniq_prvar x' ζi)).1 = pm'⟩ ∗
      uniq_body ty' x' ζi d g ζidx κ tid l' ∗ G.
  Proof.
    intros Htimeless Hmask Hfb Hfpm Hfvm.
    iIntros "#LFT #PROPH #UNIQ #Incl wand #GuardsK G (%κp & %γ & #Incl' & (Gh & Tok) & ⧗ & #Bor)".
    (* The old controller: [fp] of the value and the bytes, and [fb] of the bytes. *)
    set fπ := λ (c: (uniq_cellₛ 𝔅)),
      ((fp c.1 c.2.1, (fb c.2.1, (1%positive, (1%positive, 1%positive)))) : uniq_cellₛ 𝔄).
    iMod (proph_idx_bor_gen_map E κ (uniq_prvar x ξi) (uniq_cell x d g γ) ξidx
      (uniq_gbody κp ty (syn_pmeta x) tid l) (uniq_cell_tyi x'0)
      (uniq_gbody κp ty' pm' tid l') fπ
      (λ c, ∃ x' γ', ⌜c = uniq_cell x' d g γ'⌝ ∗ ⌜syn_pmeta x' = pm'⌝ ∗
        ghost_var γ' (1/2) (lstate_triv x') ∗ R x')%I G
      with "LFT PROPH UNIQ GuardsK [wand Gh] G Tok Bor")
      as (ζi c) "((%x' & %γ' & -> & %Hpm' & Gh2 & Rx) & #Obs & #Cζ & Bor' & G)".
    { solve_ndisj. }
    { iIntros (G' wπ ?) "#G'κ G' Body".
      iMod (uniq_gbody_triv_open with "Gh Body") as "(_ & Gh & Gh' & P)".
      iMod ("wand" with "[//] G'κ G' P") as (x') "($ & %Hpm' & Rx & P' & Bump & BackB & BackG)".
      iMod (ghost_var_alloc (lstate_triv x')) as (γ') "[Gh2 Gh2']".
      iMod (uniq_gbody_triv_close_ex _ _ _ _ _ _ _ _ d g γ' with "Gh2' P'") as (fbs' Hb') "Body'".
      have Hinh := cbrel_inh_pbrel x' fbs' Hb'.
      have Hinh' : cbrel_inh (𝔄:=𝔅) pm' by rewrite -Hpm'.
      iModIntro. iExists (uniq_cell x' d g γ'). iSplitL "Gh2 Rx".
      { iExists x', γ'. by iFrame. }
      iSplit.
      { iPureIntro. intros v Hv.
        have Hvm : sem_pmeta v.1 = pm'.
        { rewrite -Hpm'. exact (pc_cstr_uniq_meta (uniq_cell x' d g γ') v Hv). }
        split.
        - change (cell_smeta (fπ v)) with (sem_pmeta (fp v.1 v.2.1)).
          change (cell_pmeta (uniq_cell x d g γ)) with (syn_pmeta x).
          by apply Hfpm.
        - left. apply Hfb; [done|by eapply pc_cstr_brel]. }
      iExists (uniq_cellπ x' fbs' d g γ').
      iSplitR. { iApply proph_obs_true=> π. by apply pc_cstr_cellπ. }
      rewrite Hpm'. iFrame "Body'".
      iIntros (ζi y' wζ' Eq) "Pc Body".
      iMod (uniq_gbody_map_dep _ _ _ _ _ _ _ fv fp fb _ x'0 _ _ _ _ _ _ (λ π, fπ (π (uniq_prvar x'0 ζi))) with
        "LFT PROPH Incl Gh Gh' Bump BackB BackG Pc Body") as "Body";
        [by intros π|by rewrite -Hpm'; exact Eq|done|done|].
      iModIntro. iNext. iExists _. iFrame "Body". iPureIntro.
      rewrite !cell_pmeta_uniq_cell. apply Hfvm. rewrite -Hpm'. exact Eq. }
    iDestruct "Bor'" as (ζidx) "[Tok' Bor']".
    iModIntro. iExists x', ζi, ζidx. iFrame "G Rx". iSplit; [done|].
    iSplitR. { iApply (proph_obs_impl with "Obs")=> π Hπ.
      rewrite Hπ (uniq_prvar_val_irrel x' x'0). reflexivity. }
    iSplitR. { iDestruct (proph_constr_obs with "Cζ") as "O". iApply (proph_obs_impl with "O").
      intros π [Hπ _]. rewrite (uniq_prvar_val_irrel x' x'0) -Hpm'. exact Hπ. }
    iApply (uniq_body_from_parts with "Incl' [Gh2 Tok'] ⧗ [Bor']").
    - rewrite -(uniq_tokγ_retarget x' x'0). iFrame.
    - rewrite /uniq_persγ Hpm'. by rewrite (uniq_idx_bor_gen_retarget κ x' x'0).
  Qed.

  (** [uniq_body_transform_gen] at a sized old type and a given current value [x'] of the
      new borrow, whose value does not depend on the depths. *)
  Lemma uniq_body_transform_bdep {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) (ty': type 𝔅) x x' d g ξi ξidx κ tid l l' E G
    (fv: ~~𝔅 → list fbyte → ~~𝔄) (fp: 𝔅 → list fbyte → 𝔄) (fb: list fbyte → list fbyte)
    (h: nat → nat → nat * nat) (RB: list fbyte → FValue → FValue → iProp Σ) (Rx: iProp Σ)
    :
      Timeless G →
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      (∀ v bs, sem_pmeta v = syn_pmeta x' → pbrel v bs → pbrel (fp v bs) (fb bs)) →
      llft_ctx -∗
      proph_ctx -∗
      uniq_ctx -∗
      ty_lft ty ⊑ ty_lft ty' -∗
      (∀ G', ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
        ▷ uniq_payload ty tid l x d g ={E}=∗
        G' ∗ Rx ∗ ▷ uniq_payload ty' tid l' x' d g ∗
        (∀ d1 g1, ⧖(S d1 `max` g1) ={lazyE}=∗ ⧖(S (h d1 g1).1 `max` (h d1 g1).2)) ∗
        (∀ w' fbs', rfbytes_at ty' (syn_pmeta x') l' w' fbs' ={lazyB}=∗
          ∃ w, rfbytes_at ty (syn_pmeta x) l w (fb fbs') ∗ RB fbs' w' w) ∗
        (∀ y1 fbs1 d1 g1 w' w, ⌜ty'.(ty_fval) y1 = Some w'⌝ -∗ ⌜syn_pmeta y1 = syn_pmeta x'⌝ -∗
          RB fbs1 w' w -∗ ty_gho_own ty' y1 d1 g1 tid ={lazyE}=∗
          ⌜ty.(ty_fval) (fv y1 fbs1) = Some w⌝ ∗ ⌜∀ π, vπ (fv y1 fbs1) π = fp (vπ y1 π) fbs1⌝ ∗
          ⌜∃ gp, ∀ π, gp (fp (vπ y1 π) fbs1) = vπ y1 π⌝ ∗
          ty_gho_own ty (fv y1 fbs1) (h d1 g1).1 (h d1 g1).2 tid)) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗
      G -∗
      uniq_body ty x ξi d g ξidx κ tid l
      ={E}=∗ ∃ ζi ζidx , Rx ∗
      ⟨π, (π (uniq_prvar x ξi)).1 = fp (π (uniq_prvar x' ζi)).1 (π (uniq_prvar x' ζi)).2.1⟩ ∗
      ⟨π, sem_pmeta (π (uniq_prvar x' ζi)).1 = syn_pmeta x'⟩ ∗
      uniq_body ty' x' ζi d g ζidx κ tid l' ∗ G.
  Proof.
    intros Htimeless Hmask Hfb.
    iIntros "#LFT #PROPH #UNIQ #Incl wand #GuardsK G Body".
    iMod (uniq_body_transform_gen ty ty' x x' (syn_pmeta x') d g ξi ξidx κ tid l l' E G
      (λ y bs _ _, fv y bs) fp fb h RB (λ y, ⌜y = x'⌝ ∗ Rx)%I Htimeless Hmask Hfb
      with "LFT PROPH UNIQ Incl [wand] GuardsK G Body") as (x'' ζi ζidx) "([-> ?] & _ & ? & ? & ? & ?)".
    { intros. by rewrite (sem_pmeta_sized _ sized) (syn_pmeta_sized _ sized). }
    { intros. by rewrite !(syn_pmeta_sized _ sized). }
    { iIntros (G' ?) "#G'κ G' P".
      iMod ("wand" with "[//] G'κ G' P") as "($ & Rx & P' & $ & $ & BackG)". iModIntro.
      iExists x'. iFrame "P' Rx". iSplit; [done|]. iSplit; [done|].
      iIntros (y1 fbs1 d1 g1 w' w ??) "RB Gho". by iApply ("BackG" with "[//] [//] RB Gho"). }
    iModIntro. iExists ζi, ζidx. iFrame.
  Qed.

  (** [uniq_body_transform_bdep] where the old value does not depend on the bytes of the new
      borrow. *)
  Lemma uniq_body_transform_dep {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) (ty': type 𝔅) x x' d g ξi ξidx κ tid l l' E G
    (fv: ~~𝔅 → ~~𝔄) (fp: 𝔅 → 𝔄) (fb: list fbyte → list fbyte) (h: nat → nat → nat * nat)
    (RB: FValue → FValue → iProp Σ)
    :
      Timeless G →
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      (∀ v bs, sem_pmeta v = syn_pmeta x' → pbrel v bs → pbrel (fp v) (fb bs)) →
      llft_ctx -∗
      proph_ctx -∗
      uniq_ctx -∗
      ty_lft ty ⊑ ty_lft ty' -∗
      (∀ G', ⌜Timeless G'⌝ -∗ (G' &&{↑NllftG}&&> @[κ]) -∗ G' -∗
        ▷ uniq_payload ty tid l x d g ={E}=∗
        G' ∗ ▷ uniq_payload ty' tid l' x' d g ∗
        (∀ d1 g1, ⧖(S d1 `max` g1) ={lazyE}=∗ ⧖(S (h d1 g1).1 `max` (h d1 g1).2)) ∗
        (∀ w' fbs', rfbytes_at ty' (syn_pmeta x') l' w' fbs' ={lazyB}=∗
          ∃ w, rfbytes_at ty (syn_pmeta x) l w (fb fbs') ∗ RB w' w) ∗
        (∀ y1 d1 g1 w' w, ⌜ty'.(ty_fval) y1 = Some w'⌝ -∗ ⌜syn_pmeta y1 = syn_pmeta x'⌝ -∗
          RB w' w -∗ ty_gho_own ty' y1 d1 g1 tid ={lazyE}=∗
          ⌜ty.(ty_fval) (fv y1) = Some w⌝ ∗ ⌜∀ π, vπ (fv y1) π = fp (vπ y1 π)⌝ ∗
          ⌜∃ gp, ∀ π, gp (fp (vπ y1 π)) = vπ y1 π⌝ ∗
          ty_gho_own ty (fv y1) (h d1 g1).1 (h d1 g1).2 tid)) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗
      G -∗
      uniq_body ty x ξi d g ξidx κ tid l
      ={E}=∗ ∃ ζi ζidx ,
      ⟨π, (π (uniq_prvar x ξi)).1 = fp ((π (uniq_prvar x' ζi)).1)⟩ ∗
      ⟨π, sem_pmeta (π (uniq_prvar x' ζi)).1 = syn_pmeta x'⟩ ∗
      uniq_body ty' x' ζi d g ζidx κ tid l' ∗ G.
  Proof.
    intros Htimeless Hmask Hfb.
    iIntros "#LFT #PROPH #UNIQ #Incl wand #GuardsK G Body".
    iMod (uniq_body_transform_bdep ty ty' x x' d g ξi ξidx κ tid l l' E G
      (λ y _, fv y) (λ v _, fp v) fb h (λ _, RB) True%I Htimeless Hmask Hfb
      with "LFT PROPH UNIQ Incl [wand] GuardsK G Body") as (ζi ζidx) "[_ H]";
      [|iModIntro; iExists ζi, ζidx; iExact "H"].
    iIntros (G' ?) "#G'κ G' P".
    iMod ("wand" with "[//] G'κ G' P") as "($ & $ & $ & $ & BackG)". iModIntro.
    iIntros (y1 fbs1 d1 g1 w' w ??) "RB Gho". by iApply ("BackG" with "[//] [//] RB Gho").
  Qed.

  (** [uniq_body_transform_bdep] where the old payload is forced, and the old value is [fp] of the value and the bytes of the
      new borrow, with a left inverse [gp] of [fp] in the value. *)
  Lemma uniq_body_transform_bytes {𝔄 𝔅} `{!Sized 𝔄} (ty: type 𝔄) (ty': type 𝔅) x x' d g ξi ξidx κ tid l l' E G
    (fv: ~~𝔅 → list fbyte → ~~𝔄) (fp: 𝔅 → list fbyte → 𝔄) (fb: list fbyte → list fbyte)
    (h: nat → nat → nat * nat) (RB: list fbyte → FValue → FValue → iProp Σ) (Rx: iProp Σ)
    :
      Timeless G →
      (∃ gp: 𝔄 → 𝔅, ∀ v bs, gp (fp v bs) = v) → (∀ y bs π, vπ (fv y bs) π = fp (vπ y π) bs) →
      ↑Nllft ∪ ↑prophN ∪ ↑uniqN ∪ ↑gmbN ⊆ E →
      (∀ v bs, pbrel v bs → pbrel (fp v bs) (fb bs)) →
      llft_ctx -∗
      proph_ctx -∗
      uniq_ctx -∗
      κ ⊑ ty_lft ty -∗ ty_lft ty ⊑ ty_lft ty' -∗
      (▷ ty_gho_own ty x d g tid ∗ rbytes ty x l
        ={E}=∗ Rx ∗ ▷ ty_gho_own ty' x' d g tid ∗ rbytes ty' x' l' ∗
        (∀ d1 g1, ⧖(S d1 `max` g1) ={lazyE}=∗ ⧖(S (h d1 g1).1 `max` (h d1 g1).2)) ∗
        (∀ w' fbs', rfbytes_at ty' (syn_pmeta x') l' w' fbs' ={lazyB}=∗
          ∃ w, rfbytes_at ty (syn_pmeta x) l w (fb fbs') ∗ RB fbs' w' w) ∗
        (∀ y1 fbs1 d1 g1 w' w, ⌜ty'.(ty_fval) y1 = Some w'⌝ -∗ ⌜syn_pmeta y1 = syn_pmeta x'⌝ -∗
          RB fbs1 w' w -∗ ty_gho_own ty' y1 d1 g1 tid ={lazyE}=∗
          ⌜ty.(ty_fval) (fv y1 fbs1) = Some w⌝ ∗
          ty_gho_own ty (fv y1 fbs1) (h d1 g1).1 (h d1 g1).2 tid)
        ) -∗
      (G &&{↑NllftG}&&> @[κ]) -∗
      G -∗
      £1 -∗
      uniq_body ty x ξi d g ξidx κ tid l
      ={E}=∗ ∃ ζi ζidx , Rx ∗
      ⟨π, (π (uniq_prvar x ξi)).1 = fp (π (uniq_prvar x' ζi)).1 (π (uniq_prvar x' ζi)).2.1⟩ ∗
      uniq_body ty' x' ζi d g ζidx κ tid l' ∗ G.
  Proof.
    intros Htimeless [gp Hgp] Hcomm Hmask Hfb.
    iIntros "#LFT #PROPH #UNIQ #In #Incl wand #GuardsK G £ Body".
    iMod (uniq_body_transform_bdep ty ty' x x' d g ξi ξidx κ tid l l' E G fv fp fb h RB Rx
      Htimeless Hmask (λ v bs _, Hfb v bs) with "LFT PROPH UNIQ Incl [wand £] GuardsK G Body")
      as (ζi ζidx) "(? & ? & _ & ?)"; last first. { iModIntro. iExists ζi, ζidx. iFrame. }
    iIntros (G' ?) "#G'κ G' P".
    iMod (uniq_payload_force with "[] G' £ P") as "($ & #⧖ & Gho & Pt)";
      [rewrite /lazyE; solve_ndisj| |].
    { iApply (guards_transitive with "G'κ In"). }
    iMod ("wand" with "[$Gho $Pt]") as "($ & Gho' & Pt' & $ & $ & BackG)".
    iModIntro. iSplitL "Gho' Pt'". { iApply uniq_payload_intro_later. iNext. iFrame "∗#". }
    iIntros (y1 fbs1 d1 g1 w' w ??) "RB Gho". iMod ("BackG" with "[//] [//] RB Gho") as "[$ $]".
    iPureIntro. split; [done|]. exists gp. intros π. apply Hgp.
  Qed.

  (** The value part of an equalizer, composed with the controller of a unique borrow, given
      bytes related to the value. *)
  Lemma uniq_ctrl_eqz_fst {𝔄} (x₀: ~~𝔄) ξi c (wπ: proph (uniq_cellₛ 𝔄)) (uπ: proph 𝔄) fbs :
    proph_ctx -∗ ⟨π, sem_pmeta (uπ π) = syn_pmeta c.1 ∧ pbrel (uπ π) fbs⟩ -∗
    .PC[uniq_prvar x₀ ξi] c wπ -∗ (λ π, (wπ π).1) :== uπ -∗
    (λ π, (π (uniq_prvar x₀ ξi)).1) :== uπ.
  Proof.
    iIntros "#PROPH #Ou Pc Eqz".
    pose s := λ v: 𝔄, ((v, (fbs, (1%positive, (1%positive, 1%positive)))) : uniq_cellₛ 𝔄).
    iApply (proph_ctrl_eqz_compose (uniq_prvar x₀ ξi) c wπ (λ a: uniq_cellₛ 𝔄, a.1)
      s with "PROPH [] Pc Eqz"); [done|].
    iApply (proph_obs_impl with "Ou")=> π [??]. by apply pc_cstr_uniq_intro.
  Qed.

End uniq_util_bytes.
