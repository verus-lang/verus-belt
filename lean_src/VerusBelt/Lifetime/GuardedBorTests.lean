/-
Port of `src/lambda_verus/lifetime/guarded_bor_tests.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.GuardedBor

@[expose] public section

/-!
# `guarded_bor_tests` — tests of the guarded-mutable-borrows library

Port of `src/lambda_verus/lifetime/guarded_bor_tests.v`: nine tests of
`VerusBelt/Lifetime/GuardedBor.lean` on a toy instance — the placement is a key of a
ghost map, the contents are a value, and `ce s t w := s ↪[γm] t`.  The tests hold the
authority of the ghost map, so they can observe the contents.

## Porting notes

* Rocq's `ghost_mapG Σ nat nat` is iris-lean's `Iris.GhostMapG GF Nat Nat NatMap`, where
  `NatMap := fun V => Std.ExtTreeMap Nat V compare` (the map type is an `outParam`, so it
  has to be named).  `γm ↪[γ] t` is `Iris.ghost_map_elem γm (DFrac.own 1) s t`
  (notation `γm ↪◯MAP[s] t`), `ghost_map_auth γm 1 m` is
  `Iris.ghost_map_auth γm (DFrac.own 1) m` (notation `γm ↪●MAP m`), `m !! s` is
  `Iris.Std.get? m s`, `<[s:=t]> m` is `Iris.Std.insert m s t` and `delete s m` is
  `Iris.Std.delete m s` — note the flipped argument order.
* Rocq's `Local Notation cc := (gmb_c cce)` becomes an `abbrev cc`.  Because `gmbC` and
  `cce` are `def`s and not notations, proof scripts need `iunfold cc at H` /
  `iunfold gmbC at H` / `iunfold cce at H` where the Rocq script needs nothing.
* **The single `gmbG` instance.**  `GuardedBor.lean` makes `GmbG`'s `S T W` `outParam`s,
  which permits only one `GmbG GF _ _ _` instance per `GF`.  This file needs exactly one
  (`gmbG Σ nat nat unit`), so the `outParam` costs nothing here — see the "Status"
  section below.
* Rocq's `Local Lemma`s (`cc_lookup`, …, `share_timeless`) are ordinary theorems here.
  Where Rocq writes `iDestruct (cc_lookup with "Auth C") as %Hs` — which keeps `Auth`
  and `C`, because the conclusion is pure — the Lean port goes through
  `BI.persistent_entails_right` (`PORTING.md`).

## Status

All nine public tests and all six Rocq `Local Lemma`s are present with faithful
statements (each verified against the Rocq source with
`set_option pp.parens true in set_option pp.notation false in #check`), and the file
type-checks.

* The six helper lemmas (`cc_lookup`, `cc_update`, `cc_delete`, `cc_insert`,
  `ccp_lookup`, `share_timeless`) are proved and `#print axioms`-clean
  (`[propext, Classical.choice, Quot.sound]`).
* Eight of the nine tests are proved.  They are **not** `sorryAx`-free, because every one
  of them goes through at least one `guarded_bor.v` lemma that is still `sorry`ed in
  `VerusBelt/Lifetime/GuardedBor.lean` — `gmb_create`/`gmb_create_mask` (via
  `gmb_create_key`), `gmb_destroy`, `gmb_move`, `gmb_share`, `gmb_lend*`,
  `gmb_b_uniq_settle` (via `gmb_claim_take`).  Closing those makes these tests real with
  no further work here.
* `test_relend_sub_lifetime` carries `[OrdIncN (IResUR GF)]` (approved deviation): the Lean
  `guards_and_point` (`VerusBelt/Guarding/Guard/Laws.lean`, the whole `pointProp` family of
  guard rules) carries it because iris-lean's `sep` is an ordered decomposition. Discharge it
  at a concrete bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`. **All nine tests are
  proved and the file has no `sorry`.**
-/

namespace VerusBelt.Lifetime

open Iris hiding box slice SliceName
open Iris.BI Iris.Std OFE Iris.Auth
open Iris.BI.BigSepS Iris.BI.BigSepL
open VerusBelt.Guarding
open VerusBelt.Guarding.Internal (AuthCF)
open VerusBelt.Guarding.Lib (slice box)
open VerusBelt.Util
open VerusBelt.Lifetime.Internals hiding LlftLogicGS Nllft NllftG NllftUsr NllftUsr2 NllftO

local stepindex Nat

/-- Rocq's `gmap nat nat` as a map *functor*: the type of maps the toy ghost map of
`guarded_bor_tests.v` uses.  It has to be named because `Iris.GhostMapG`'s map argument is
an `outParam`. -/
abbrev NatMap : Type → Type := fun V => Std.ExtTreeMap Nat V compare

section GmbTests

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF]
variable [GmbG GF Nat Nat Unit] [GhostMapG GF Nat Nat NatMap]
variable (γm : GName)

local bi (IProp GF)

/-! ## Plumbing

`VerusBelt/Guarding/Guard/Laws.lean` keeps these `private`, so they are re-derived here
(see the note in `PORTING.md`). -/

omit L [InvGS GF] [GmbG GF Nat Nat Unit] [GhostMapG GF Nat Nat NatMap] in
/-- Use a lemma stated in Rocq's `⊢ A -∗ B -∗ C` shape as an `A ∗ B ⊢ C` entailment. -/
private theorem sep_of_wand₂ {A B C : IProp GF} (h : ⊢ iprop(A -∗ B -∗ C)) :
    iprop(A ∗ B) ⊢ C :=
  ((sep_mono_left (emp_sep.mpr.trans (sep_mono_left h))).trans
    (sep_mono_left wand_elim_left)).trans wand_elim_left

omit L [InvGS GF] [GmbG GF Nat Nat Unit] [GhostMapG GF Nat Nat NatMap] in
/-- `↑NllftG ⊆ ↑Nllft`.  `Borrows.lean` keeps its copy `private`. -/
private theorem nllftG_sub_nllft : (↑NllftG : CoPset) ⊆ (↑Nllft : CoPset) :=
  nclose_subseteq Nllft "guarding"

/-! ## The toy instance

The placement is a key of a ghost map, the contents are a value, and the exact contents
`ce s t w` are the points-to `s ↪[γm] t` (the witness `w : unit` is trivial). -/

/-- `guarded_bor_tests.cce` (a `Local Definition`). -/
def cce (s t : Nat) (_ : Unit) : IProp GF := ghost_map_elem γm (DFrac.own 1) s t

/-- `guarded_bor_tests.cce_timeless` (a `Local Instance`). -/
instance cce_timeless (s t : Nat) (w : Unit) : Timeless (cce (GF := GF) γm s t w) := by
  unfold cce; infer_instance

/-- `guarded_bor_tests.cc` (Rocq `Local Notation cc := (gmb_c cce)`). -/
abbrev cc (s t : Nat) : IProp GF := gmbC (cce (GF := GF) γm) s t

omit L [InvGS GF] [GmbG GF Nat Nat Unit] in
/-- `guarded_bor_tests.cc_lookup` (a `Local Lemma`). -/
theorem cc_lookup (m : NatMap Nat) (s t : Nat) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m -∗ cc γm s t
      -∗ ⌜get? m s = some t⌝) := by
  iintro A C
  iunfold cc at C
  iunfold gmbC at C
  icases C with ⟨%w, C2⟩
  iunfold cce at C2
  iapply ghost_map_lookup $$ A C2

omit L [InvGS GF] [GmbG GF Nat Nat Unit] in
/-- `guarded_bor_tests.cc_update` (a `Local Lemma`). -/
theorem cc_update (t' : Nat) (m : NatMap Nat) (s t : Nat) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m -∗ cc γm s t
      ==∗ (ghost_map_auth (GF := GF) γm (DFrac.own 1) (insert m s t') ∗ cc γm s t')) := by
  iintro A C
  iunfold cc at C
  iunfold gmbC at C
  icases C with ⟨%w, C2⟩
  iunfold cce at C2
  imod (Iris.ghost_map_update (γ := γm) (m := m) (k := s) (v := t) t') $$ A C2
    with ⟨A2, C3⟩
  imodintro
  isplitl [A2]
  · iexact A2
  · iunfold cc
    iunfold gmbC
    iexists ()
    iunfold cce
    iexact C3

omit L [InvGS GF] [GmbG GF Nat Nat Unit] in
/-- `guarded_bor_tests.cc_delete` (a `Local Lemma`). -/
theorem cc_delete (m : NatMap Nat) (s t : Nat) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m -∗ cc γm s t
      ==∗ ghost_map_auth (GF := GF) γm (DFrac.own 1) (delete m s)) := by
  iintro A C
  iunfold cc at C
  iunfold gmbC at C
  icases C with ⟨%w, C2⟩
  iunfold cce at C2
  iapply Iris.ghost_map_delete (γ := γm) (m := m) s t $$ A C2

omit L [InvGS GF] [GmbG GF Nat Nat Unit] in
/-- `guarded_bor_tests.cc_insert` (a `Local Lemma`). -/
theorem cc_insert (s t : Nat) (m : NatMap Nat) (hnone : get? m s = none) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m
      ==∗ (ghost_map_auth (GF := GF) γm (DFrac.own 1) (insert m s t) ∗ cc γm s t)) := by
  iintro A
  imod (Iris.ghost_map_insert (γ := γm) (m := m) s t hnone) $$ A with ⟨A2, C⟩
  imodintro
  isplitl [A2]
  · iexact A2
  · iunfold cc
    iunfold gmbC
    iexists ()
    iunfold cce
    iexact C

omit L [InvGS GF] in
/-- `guarded_bor_tests.ccp_lookup` (a `Local Lemma`). -/
theorem ccp_lookup (γ : GmbName) (m : NatMap Nat) (s t : Nat) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m
      -∗ (∃ w : Unit, cce γm s t w ∗ gmbPin (GF := GF) (S := Nat) (T := Nat) γ w)
      -∗ ⌜get? m s = some t⌝) := by
  iintro A ⟨%w, C, -⟩
  iunfold cce at C
  iapply ghost_map_lookup $$ A C

omit [GmbG GF Nat Nat Unit] [GhostMapG GF Nat Nat NatMap] in
/-- `guarded_bor_tests.share_timeless` (a `Local Lemma`).

A share of an owned (timeless) resource at `κ`, as the typing layer makes it. -/
theorem share_timeless (κ : Lft) (P : IProp GF) [Timeless P] :
    ⊢ iprop(P ={(↑Nllft : CoPset)}=∗
      ((llftAlive (GF := GF) κ &&{(↑NllftG : CoPset)}&&> P)
        ∗ (llftDead κ ={(↑Nllft : CoPset)}=∗ ▷ P))) := by
  iintro HP
  imod (llftl_borrow_shared (↑Nllft : CoPset) κ P (fun _ hx => hx)) $$ [HP]
    with ⟨#G, Inh⟩
  · inext
    iexact HP
  · imodintro
    isplitl []
    · iapply guards_remove_later_rhs (llftAlive (GF := GF) κ) P (↑NllftG : CoPset)
      iexact G
    · iexact Inh

/-! ## The tests -/

/-- `guarded_bor_tests.test_create_destroy`.

(L0) Create and destroy. -/
theorem test_create_destroy (s t : Nat) :
    ⊢ iprop(cc (GF := GF) γm s t ={(↑Nllft : CoPset)}=∗ cc γm s t) := by
  iintro C
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  iapply gmb_destroy (cce (GF := GF) γm) (↑Nllft : CoPset) γ s t (fun _ hx => hx)
    $$ Inv A B

/-- `guarded_bor_tests.test_move`.

(L1) A move that changes the placement; then destroy.  The mover learns the value of the
contents only from the contents themselves. -/
theorem test_move (m : NatMap Nat) (s s' t : Nat) (hs' : get? m s' = none) :
    ⊢ iprop(ghost_map_auth (GF := GF) γm (DFrac.own 1) m -∗ cc γm s t
      ={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=∗
        (∃ m' : NatMap Nat, ghost_map_auth (GF := GF) γm (DFrac.own 1) m' ∗ cc γm s' t)) := by
  iintro Auth C
  icases (BI.persistent_entails_right (sep_of_wand₂ (cc_lookup γm m s t)))
    $$ [$Auth $C] with ⟨%hs, Auth, C⟩
  imod (gmb_create (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  have hmove : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
      ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
    rw [hb]; exact fun x hx => (LawfulSet.mem_union.mp hx).elim id
      (fun h => absurd h LawfulSet.mem_empty)
  imod (gmb_move (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s hmove)
    $$ Inv A with ⟨%t0, C, Back⟩
  icases (BI.persistent_entails_right (sep_of_wand₂ (cc_lookup γm m s t0)))
    $$ [$Auth $C] with ⟨%hs0, Auth, C⟩
  have ht0 : t0 = t := by rw [hs] at hs0; exact (Option.some.inj hs0).symm
  subst t0
  imod (cc_delete γm m s t) $$ Auth C with Auth
  have hne : s ≠ s' := by
    intro h
    rw [h] at hs
    rw [hs] at hs'
    cases hs'
  have hdel : get? (delete m s) s' = none := by
    rw [LawfulPartialMap.get?_delete_ne hne]; exact hs'
  imod (cc_insert γm s' t (delete m s) hdel) $$ Auth with ⟨Auth, C⟩
  imod Back $$ %s' C with A
  imod (gmb_destroy (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s' t
    LawfulSet.union_subset_left) $$ Inv A B with C
  imodintro
  iexists (insert (delete m s) s' t)
  isplitl [Auth]
  · iexact Auth
  · iexact C

/-- `guarded_bor_tests.test_share_read`.

(L2) Shared read: the owner shares the move right and the permission holder shares the
permission, at the same lifetime; the contents are then readable. -/
theorem test_share_read (m : NatMap Nat) (s t : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ ghost_map_auth (GF := GF) γm (DFrac.own 1) m
      -∗ cc γm s t ={(↑Nllft : CoPset)}=∗
        (⌜get? m s = some t⌝ ∗ ghost_map_auth (GF := GF) γm (DFrac.own 1) m)) := by
  iintro #LFT Auth C
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%κ, Alive, -⟩
  imod (share_timeless κ (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)) $$ A
    with ⟨#Ga, -⟩
  imod (share_timeless κ (gmbB (GF := GF) (S := Nat) (W := Unit) γ t)) $$ B
    with ⟨#Gb, -⟩
  ihave #Gc : (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); 0}&&>
      iprop(∃ w : Unit, cce γm s t w ∗ gmbPin (S := Nat) (T := Nat) γ w)) $$ []
  · iapply gmb_share (cce (GF := GF) γm) (llftAlive (GF := GF) κ) (↑NllftG : CoPset) 0
      γ s t (nclose_subseteq NllftG "user") $$ Inv Ga Gb
  · imod (sep_of_wand₂ (guards_open (llftAlive (GF := GF) κ)
        iprop(∃ w : Unit, cce γm s t w ∗ gmbPin (S := Nat) (T := Nat) γ w)
        (↑Nllft : CoPset) (↑NllftG : CoPset) nllftG_sub_nllft)) $$ [$Gc $Alive]
      with ⟨C, Hcl⟩
    icases (BI.persistent_entails_right (sep_of_wand₂ (ccp_lookup γm γ m s t)))
      $$ [$Auth $C] with ⟨%hs, Auth, C⟩
    imod Hcl $$ C with -
    imodintro
    isplitl []
    · ipureintro; exact hs
    · iexact Auth

/-- `guarded_bor_tests.test_lend_write_end_move`.

(L3) and (L4): lend the contents for `κ`, write through the borrow, and end `κ`.  The
permission side gets back `gmb_b` at the final value (observed with (L2), from the owned
`gmb_a` and `gmb_b`); the owner can then move. -/
theorem test_lend_write_end_move [OrdIncN (IResUR GF)] (m : NatMap Nat) (s t t' : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ ghost_map_auth (GF := GF) γm (DFrac.own 1) m
      -∗ cc γm s t -∗ £ 1
      -∗ |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ m' : NatMap Nat, ∃ γ : GmbName,
             ghost_map_auth (GF := GF) γm (DFrac.own 1) m' ∗ gmbInv (cce γm) γ
               ∗ gmbA (T := Nat) (W := Unit) γ s ∗ gmbB (S := Nat) (W := Unit) γ t'
               ∗ ⌜get? m' s = some t'⌝) := by
  iintro #LFT Auth C Lc
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%κ, Alive, #End⟩
  imod (share_timeless κ (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)) $$ A
    with ⟨#Ga, InhA⟩
  imod (llftl_borrow (↑Nllft : CoPset) κ
      iprop(∃ t : Nat, gmbB (GF := GF) (S := Nat) (W := Unit) γ t) (fun _ hx => hx))
    $$ LFT [B] with ⟨Bor, InhB⟩
  · inext
    iexists t
    iexact B
  · imod (gmb_lend (cce (GF := GF) γm) (↑Nllft : CoPset) γ κ s (fun _ hx => hx))
      $$ LFT Inv Ga Lc Bor Alive with ⟨Bor, Alive⟩
    imod (llftl_bor_acc (↑Nllft : CoPset)
        iprop(∃ t : Nat, gmbC (cce (GF := GF) γm) s t) κ (fun _ hx => hx))
      $$ LFT Bor Alive with ⟨⟨%t0, >C⟩, Close⟩
    imod (cc_update γm t' m s t0) $$ Auth C with ⟨Auth, C⟩
    ihave Cl := Close $$ %iprop(∃ t : Nat, cc (GF := GF) γm s t)
    imod Cl $$ [C] with ⟨Bor, Alive⟩
    · isplitr
      · inext
        iintro ⟨HQ, -⟩
        imodintro
        iexact HQ
      · inext
        iexists t'
        iexact C
    · imodintro
      imod End $$ Alive with Dead
      imodintro
      inext
      imod Dead with #Dead
      imod InhA $$ Dead with >A
      imod InhB $$ Dead with ⟨%t1, >B⟩
      ihave #Gc : (iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
            ∗ gmbB (S := Nat) (W := Unit) γ t1)
          &&{(↑NllftG : CoPset); 0}&&>
            iprop(∃ w : Unit, cce γm s t1 w ∗ gmbPin (S := Nat) (T := Nat) γ w)) $$ []
      · iapply gmb_share (cce (GF := GF) γm)
          iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
            ∗ gmbB (S := Nat) (W := Unit) γ t1)
          (↑NllftG : CoPset) 0 γ s t1 (nclose_subseteq NllftG "user") $$ Inv [] []
        · iapply guards_weaken_sep_l (↑NllftG : CoPset)
            (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)
            (gmbB (GF := GF) (S := Nat) (W := Unit) γ t1) 0
        · iapply guards_weaken_sep_r (↑NllftG : CoPset)
            (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)
            (gmbB (GF := GF) (S := Nat) (W := Unit) γ t1) 0
      · imod (sep_of_wand₂ (guards_open
            iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
              ∗ gmbB (S := Nat) (W := Unit) γ t1)
            iprop(∃ w : Unit, cce γm s t1 w ∗ gmbPin (S := Nat) (T := Nat) γ w)
            (↑Nllft : CoPset) (↑NllftG : CoPset) nllftG_sub_nllft))
          $$ [$Gc $A $B] with ⟨C, Hcl⟩
        icases (BI.persistent_entails_right
          (sep_of_wand₂ (ccp_lookup γm γ (insert m s t') s t1)))
          $$ [$Auth $C] with ⟨%hs, Auth, C⟩
        rw [LawfulPartialMap.get?_insert_eq (rfl : s = s)] at hs
        have ht1 : t1 = t' := (Option.some.inj hs).symm
        subst t1
        imod Hcl $$ C with ⟨A, B⟩
        imodintro
        have hmove : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
            ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
          rw [hb]; exact fun x hx => (LawfulSet.mem_union.mp hx).elim id
            (fun h => absurd h LawfulSet.mem_empty)
        imod (gmb_move (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s
          hmove) $$ Inv A with ⟨%t2, C, Back⟩
        icases (BI.persistent_entails_right
          (sep_of_wand₂ (cc_lookup γm (insert m s t') s t2)))
          $$ [$Auth $C] with ⟨%hs2, Auth, C⟩
        rw [LawfulPartialMap.get?_insert_eq (rfl : s = s)] at hs2
        have ht2 : t2 = t' := (Option.some.inj hs2).symm
        subst t2
        imod Back $$ %s C with A
        imodintro
        iexists (insert m s t')
        iexists γ
        isplitl [Auth]
        · iexact Auth
        · isplitl []
          · iexact Inv
          · isplitl [A]
            · iexact A
            · isplitl [B]
              · iexact B
              · ipureintro
                exact LawfulPartialMap.get?_insert_eq rfl

/-- `guarded_bor_tests.test_lend_abandoned`.

(L4), the owner's side alone: the lender never touches its borrow or its inheritance
again; after `κ` ends, the owner moves. -/
theorem test_lend_abandoned [OrdIncN (IResUR GF)] (s t : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ cc γm s t -∗ £ 1
      -∗ |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ t' : Nat, cc γm s t') := by
  iintro #LFT C Lc
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%κ, Alive, #End⟩
  imod (share_timeless κ (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)) $$ A
    with ⟨#Ga, InhA⟩
  imod (llftl_borrow (↑Nllft : CoPset) κ
      iprop(∃ t : Nat, gmbB (GF := GF) (S := Nat) (W := Unit) γ t) (fun _ hx => hx))
    $$ LFT [B] with ⟨Bor, -⟩
  · inext
    iexists t
    iexact B
  · imod (gmb_lend (cce (GF := GF) γm) (↑Nllft : CoPset) γ κ s (fun _ hx => hx))
      $$ LFT Inv Ga Lc Bor Alive with ⟨-, Alive⟩
    imodintro
    imod End $$ Alive with Dead
    imodintro
    inext
    imod Dead with #Dead
    imod InhA $$ Dead with >A
    imodintro
    have hmove : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
        ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
      rw [hb]; exact fun x hx => (LawfulSet.mem_union.mp hx).elim id
        (fun h => absurd h LawfulSet.mem_empty)
    imod (gmb_move (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s hmove)
      $$ Inv A with ⟨%t', C, -⟩
    imodintro
    iexists t'
    iexact C

/-- `guarded_bor_tests.test_lend_later`.

(L3) with a share at step-index 1 (any step-index is accepted): the owner's share is a
frozen full borrow (`llftl_bor_guard`).  The lend costs one credit, and prepays two for
the move. -/
theorem test_lend_later [OrdIncN (IResUR GF)] (s t : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ cc γm s t -∗ £ 1 -∗ £ 2
      -∗ |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ t' : Nat, cc γm s t') := by
  iintro #LFT C Lc1 Lc2
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%κ, Alive, #End⟩
  imod (llftl_borrow (↑Nllft : CoPset) κ
      (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) (fun _ hx => hx)) $$ LFT [A]
    with ⟨BorA, InhA⟩
  · inext
    iexact A
  · imod (llftl_bor_guard (↑Nllft : CoPset) κ
        (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) (fun _ hx => hx)) $$ LFT BorA
      with #Ga
    imod (llftl_borrow (↑Nllft : CoPset) κ
        iprop(∃ t : Nat, gmbB (GF := GF) (S := Nat) (W := Unit) γ t) (fun _ hx => hx))
      $$ LFT [B] with ⟨Bor, -⟩
    · inext
      iexists t
      iexact B
    · imod (gmb_lend_later (cce (GF := GF) γm) (↑Nllft : CoPset) γ κ s 1
          (fun _ hx => hx)) $$ LFT Inv Ga Lc1 [Lc2] Bor Alive with ⟨-, Alive⟩
      · iexact Lc2
      · imodintro
        imod End $$ Alive with Dead
        imodintro
        inext
        imod Dead with #Dead
        imod InhA $$ Dead with >A
        imodintro
        have hmove : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
            ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
          rw [hb]; exact fun x hx => (LawfulSet.mem_union.mp hx).elim id
            (fun h => absurd h LawfulSet.mem_empty)
        imod (gmb_move (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s
          hmove) $$ Inv A with ⟨%t', C, -⟩
        imodintro
        iexists t'
        iexact C

/-- `guarded_bor_tests.test_relend_sub_lifetime`.

The shape of the typing layer: the owner shares `gmb_a` at `α`; two successive mutable
lends at `α ⊓ β1` and `α ⊓ β2` (through the guarded accessor, holding
`llftAlive α ∗ llftAlive βi`); each lend ends with its `βi`.  The owner gets `gmb_a` back
only from the inheritance of its share, i.e. after `α` has ended, and then every lend
lifetime `α ⊓ βi` has ended too.  So the case of (L1) in which the state is still lent out
(`GmbOut κ`), refuted inside `gmb_move` with the guard stored by the lend, is never
reached: the move below finds the state `GmbIn`. **Deviation from Rocq (approved):** carries `[OrdIncN (IResUR GF)]`, which the Rocq statement
does not. iris-lean's `sep` is an *ordered* decomposition, so Split-Own genuinely needs it and
`OrdIncN (IResUR GF)` is not synthesizable from the bundle interface; it reaches here through
`llftl_bor_acc_special` / `guards_and_point`. Discharge it at a concrete bundle with
`VerusBelt.Guarding.Internal.ordIncN_iResUR`. -/
theorem test_relend_sub_lifetime [OrdIncN (IResUR GF)] (s t : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ cc γm s t -∗ £ 2
      -∗ |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset)}=> |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ t' : Nat, cc γm s t') := by
  -- `llftl_intersect_incl_l`, in the unfolded (guard) shape `iapply` needs.
  have hil : ∀ κ κ' : Lft, (⊢ (llftAlive (GF := GF) (κ ⊓ κ')
      &&{(↑NllftG : CoPset); 0}&&> llftAlive κ)) :=
    fun κ κ' => llftl_intersect_incl_l κ κ'
  iintro #LFT C Lc
  have hsp : (iprop(£ (2 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (1 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 1)).mp
  icases hsp $$ Lc with ⟨Lc1, Lc2⟩
  imod (gmb_create (cce (GF := GF) γm) (↑Nllft : CoPset) s t) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  have hmove : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
      ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
    rw [hb]; exact fun x hx => (LawfulSet.mem_union.mp hx).elim id
      (fun h => absurd h LawfulSet.mem_empty)
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%α, Alpha, #EndA⟩
  imod (share_timeless α (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)) $$ A
    with ⟨#Ga, InhA⟩
  -- first lend, at `α ⊓ β1`
  imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT with ⟨%β1, Beta1, #EndB1⟩
  imod (llftl_borrow (↑Nllft : CoPset) (α ⊓ β1)
      iprop(∃ t : Nat, gmbB (GF := GF) (S := Nat) (W := Unit) γ t) (fun _ hx => hx))
    $$ LFT [B] with ⟨Bor, InhB⟩
  · inext
    iexists t
    iexact B
  · ihave #Ga1 : (llftAlive (GF := GF) (α ⊓ β1) &&{(↑NllftG : CoPset); 0}&&>
        gmbA (T := Nat) (W := Unit) γ s) $$ []
    · iapply guards_transitive (↑NllftG : CoPset) (llftAlive (GF := GF) (α ⊓ β1))
        (llftAlive α) (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) $$ [] Ga
      · iapply hil α β1
    · ihave #Gk1 : (iprop(llftAlive (GF := GF) α ∗ llftAlive β1)
          &&{(↑NllftG : CoPset); 0}&&> llftAlive (α ⊓ β1)) $$ []
      · iapply guards_and_point iprop(llftAlive (GF := GF) α ∗ llftAlive β1)
          (llftAlive (GF := GF) α) (llftAlive β1) (llftAlive (α ⊓ β1))
          (↑NllftG : CoPset) 0 (point_prop_llft_alive (GF := GF) (α ⊓ β1))
          (llftl_tok_inter_and (GF := GF) α β1).mpr $$ [] []
        · iapply guards_weaken_sep_l (↑NllftG : CoPset) (llftAlive (GF := GF) α)
            (llftAlive β1) 0
        · iapply guards_weaken_sep_r (↑NllftG : CoPset) (llftAlive (GF := GF) α)
            (llftAlive β1) 0
      · imod (gmb_lend_guarded (cce (GF := GF) γm) (↑Nllft : CoPset)
            iprop(llftAlive (GF := GF) α ∗ llftAlive β1) γ (α ⊓ β1) s
            (fun _ hx => hx)) $$ LFT Inv Ga1 Lc1 Bor Gk1 [$Alpha $Beta1]
          with ⟨-, Alpha, Beta1⟩
        imodintro
        imod EndB1 $$ Beta1 with Dead
        imodintro
        inext
        imod Dead with #Dead1
        ihave #Dk1 : llftDead (GF := GF) (α ⊓ β1) $$ []
        · iapply (llftl_end_inter (GF := GF) α β1).mpr
          iright
          iexact Dead1
        · imod InhB $$ Dk1 with ⟨%t1, >B⟩
          -- second lend, at `α ⊓ β2`
          imod (llftl_begin (↑Nllft : CoPset) (fun _ hx => hx)) $$ LFT
            with ⟨%β2, Beta2, #EndB2⟩
          imod (llftl_borrow (↑Nllft : CoPset) (α ⊓ β2)
              iprop(∃ t : Nat, gmbB (GF := GF) (S := Nat) (W := Unit) γ t)
              (fun _ hx => hx)) $$ LFT [B] with ⟨Bor, -⟩
          · inext
            iexists t1
            iexact B
          · ihave #Ga2 : (llftAlive (GF := GF) (α ⊓ β2) &&{(↑NllftG : CoPset); 0}&&>
                gmbA (T := Nat) (W := Unit) γ s) $$ []
            · iapply guards_transitive (↑NllftG : CoPset) (llftAlive (GF := GF) (α ⊓ β2))
                (llftAlive α) (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) $$ [] Ga
              · iapply hil α β2
            · ihave #Gk2 : (iprop(llftAlive (GF := GF) α ∗ llftAlive β2)
                  &&{(↑NllftG : CoPset); 0}&&> llftAlive (α ⊓ β2)) $$ []
              · iapply guards_and_point iprop(llftAlive (GF := GF) α ∗ llftAlive β2)
                  (llftAlive (GF := GF) α) (llftAlive β2) (llftAlive (α ⊓ β2))
                  (↑NllftG : CoPset) 0 (point_prop_llft_alive (GF := GF) (α ⊓ β2))
                  (llftl_tok_inter_and (GF := GF) α β2).mpr $$ [] []
                · iapply guards_weaken_sep_l (↑NllftG : CoPset) (llftAlive (GF := GF) α)
                    (llftAlive β2) 0
                · iapply guards_weaken_sep_r (↑NllftG : CoPset) (llftAlive (GF := GF) α)
                    (llftAlive β2) 0
              · imod (gmb_lend_guarded (cce (GF := GF) γm) (↑Nllft : CoPset)
                    iprop(llftAlive (GF := GF) α ∗ llftAlive β2) γ (α ⊓ β2) s
                    (fun _ hx => hx)) $$ LFT Inv Ga2 Lc2 Bor Gk2 [$Alpha $Beta2]
                  with ⟨-, Alpha, Beta2⟩
                imodintro
                imodintro
                imod EndB2 $$ Beta2 with Dead
                imodintro
                inext
                imod Dead with #Dead2
                -- end `α`; the owner moves
                imodintro
                imodintro
                imod EndA $$ Alpha with Dead
                imodintro
                inext
                imod Dead with #DeadA
                imod InhA $$ DeadA with >A
                imodintro
                imod (gmb_move (cce (GF := GF) γm)
                  ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s hmove) $$ Inv A
                  with ⟨%t', C, -⟩
                imodintro
                iexists t'
                iexact C

/-- `guarded_bor_tests.test_lazy_lend_claim`.

A lazy lend (the back-map stores the final contents with a settle law), in an instance
whose bytes mask is `↑Nllft`: write through the borrow, end `κ`; the lender's inheritance
is a claim, which it takes: it settles the lend, and gets the permission at the final
value (observed with (L2)). -/
theorem test_lazy_lend_claim [OrdIncN (IResUR GF)] (m : NatMap Nat) (s t t' : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ ghost_map_auth (GF := GF) γm (DFrac.own 1) m
      -∗ cc γm s t -∗ £ 7
      -∗ |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=>
           |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ m' : NatMap Nat, ∃ γ : GmbName,
             ghost_map_auth (GF := GF) γm (DFrac.own 1) m' ∗ gmbInv (cce γm) γ
               ∗ gmbA (T := Nat) (W := Unit) γ s ∗ gmbB (S := Nat) (W := Unit) γ t'
               ∗ ⌜get? m' s = some t'⌝) := by
  iintro #LFT Auth C Lc
  have hsp1 : (iprop(£ (7 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (6 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 6)).mp
  icases hsp1 $$ Lc with ⟨Lci, Lc⟩
  have hsp2 : (iprop(£ (6 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (5 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 5)).mp
  icases hsp2 $$ Lc with ⟨Lc1, Lc⟩
  have hsp3 : (iprop(£ (5 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (4 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 4)).mp
  icases hsp3 $$ Lc with ⟨Pre, Lc4⟩
  imod (gmb_create_mask (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset))
      (↑Nllft : CoPset) s t (ndot_ne_disjoint nroot (by decide))) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) LawfulSet.union_subset_left)
    $$ LFT with ⟨%κ, Alive, #End⟩
  have hmono : (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) ⊢
      iprop(|={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=>
        ((llftAlive (GF := GF) κ
            &&{(↑NllftG : CoPset)}&&> gmbA (T := Nat) (W := Unit) γ s)
          ∗ (llftDead κ ={(↑Nllft : CoPset)}=∗
              ▷ gmbA (GF := GF) (T := Nat) (W := Unit) γ s))) :=
    (wand_entails (share_timeless κ (gmbA (GF := GF) (T := Nat) (W := Unit) γ s))).trans
      (fupd_mask_mono LawfulSet.union_subset_left)
  imod hmono $$ A with ⟨#Ga, InhA⟩
  imod (llftl_borrow ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) κ
      (gmbBUniq (cce (GF := GF) γm) γ (fun _ => (iprop(True) : IProp GF)))
      LawfulSet.union_subset_left) $$ LFT [B] with ⟨Bor, InhB⟩
  · inext
    iapply gmb_b_uniq_intro (cce (GF := GF) γm) γ (fun _ => (iprop(True) : IProp GF)) t
      $$ B
    itrivial
  · imod (lc_zero (PROP := IProp GF)) with Lc0
    have hlend : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
        ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
      rw [hb]
      intro x hx
      rcases LawfulSet.mem_union.mp hx with h | h
      · exact h
      · exact LawfulSet.mem_union.mpr (Or.inl h)
    imod (gmb_lend_guarded_lazy (cce (GF := GF) γm)
        ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) (llftAlive (GF := GF) κ) γ κ s 0
        iprop(∃ t : Nat, cc (GF := GF) γm s t)
        (fun _ => (iprop(True) : IProp GF)) hlend)
      $$ LFT Inv Ga Lc0 [Pre] Lc1 Lc4 Bor [] Alive [] [] with ⟨Bor, Alive⟩
    · iexact Pre
    · iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
    · iintro %t0 - C
      imodintro
      inext
      iexists t0
      iexact C
    · imodintro
      iintro ⟨%t0, C⟩ -
      imodintro
      iexists t0
      isplitl [C]
      · iexact C
      · itrivial
    · -- write through the borrow, at the `↑Nllft` mask of the lifetime logic
      imod (Iris.fupd_mask_subseteq (E1 := (↑Nllft : CoPset) ∪ (↑gmbN : CoPset))
        (E2 := (↑Nllft : CoPset)) LawfulSet.union_subset_left) with Restore
      imod (llftl_bor_acc (↑Nllft : CoPset) iprop(∃ t : Nat, cc (GF := GF) γm s t) κ
          (fun _ hx => hx)) $$ LFT Bor Alive with ⟨⟨%t0, >C⟩, Close⟩
      imod (cc_update γm t' m s t0) $$ Auth C with ⟨Auth, C⟩
      ihave Cl := Close $$ %iprop(∃ t : Nat, cc (GF := GF) γm s t)
      imod Cl $$ [C] with ⟨Bor, Alive⟩
      · isplitr
        · inext
          iintro ⟨HQ, -⟩
          imodintro
          iexact HQ
        · inext
          iexists t'
          iexact C
      · imod Restore with -
        -- end `κ`
        imodintro
        imod End $$ Alive with Dead
        imodintro
        inext
        imod Dead with #Dead
        imod InhA $$ Dead with >A
        imod InhB $$ Dead with Claim
        imodintro
        imod (Iris.lc_fupd_elim_later
          (E := (↑Nllft : CoPset) ∪ (↑gmbN : CoPset))) $$ Lci Claim with Claim
        -- the lender takes its claim: the lend is settled
        have hsettle : (((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset))
            ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
            ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
          rw [hb]
          intro x hx
          rcases LawfulSet.mem_union.mp hx with h | h
          · rcases LawfulSet.mem_union.mp h with h' | h'
            · rcases LawfulSet.mem_union.mp h' with h'' | h''
              · exact LawfulSet.mem_union.mpr
                  (Or.inl (nclose_subseteq Nllft "user" x h''))
              · exact LawfulSet.mem_union.mpr (Or.inl (nllftG_sub_nllft x
                  (nclose_subseteq NllftG "user" x h'')))
            · exact LawfulSet.mem_union.mpr (Or.inr h')
          · exact LawfulSet.mem_union.mpr (Or.inl h)
        imod (gmb_b_uniq_settle (cce (GF := GF) γm)
            ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ
            (fun _ => (iprop(True) : IProp GF)) hsettle) $$ Inv Claim
          with ⟨%t1, B, -⟩
        ihave #Gc : (iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
              ∗ gmbB (S := Nat) (W := Unit) γ t1)
            &&{(↑NllftG : CoPset); 0}&&>
              iprop(∃ w : Unit, cce γm s t1 w ∗ gmbPin (S := Nat) (T := Nat) γ w)) $$ []
        · iapply gmb_share (cce (GF := GF) γm)
            iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
              ∗ gmbB (S := Nat) (W := Unit) γ t1)
            (↑NllftG : CoPset) 0 γ s t1 (nclose_subseteq NllftG "user") $$ Inv [] []
          · iapply guards_weaken_sep_l (↑NllftG : CoPset)
              (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)
              (gmbB (GF := GF) (S := Nat) (W := Unit) γ t1) 0
          · iapply guards_weaken_sep_r (↑NllftG : CoPset)
              (gmbA (GF := GF) (T := Nat) (W := Unit) γ s)
              (gmbB (GF := GF) (S := Nat) (W := Unit) γ t1) 0
        · imod (sep_of_wand₂ (guards_open
              iprop(gmbA (GF := GF) (T := Nat) (W := Unit) γ s
                ∗ gmbB (S := Nat) (W := Unit) γ t1)
              iprop(∃ w : Unit, cce γm s t1 w ∗ gmbPin (S := Nat) (T := Nat) γ w)
              ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) (↑NllftG : CoPset)
              (fun x hx => LawfulSet.mem_union.mpr (Or.inl (nllftG_sub_nllft x hx)))))
            $$ [$Gc $A $B] with ⟨C, Hcl⟩
          icases (BI.persistent_entails_right
            (sep_of_wand₂ (ccp_lookup γm γ (insert m s t') s t1)))
            $$ [$Auth $C] with ⟨%hs, Auth, C⟩
          rw [LawfulPartialMap.get?_insert_eq (rfl : s = s)] at hs
          have ht1 : t1 = t' := (Option.some.inj hs).symm
          subst t1
          imod Hcl $$ C with ⟨A, B⟩
          imodintro
          iexists (insert m s t')
          iexists γ
          isplitl [Auth]
          · iexact Auth
          · isplitl []
            · iexact Inv
            · isplitl [A]
              · iexact A
              · isplitl [B]
                · iexact B
                · ipureintro
                  exact LawfulPartialMap.get?_insert_eq rfl

/-- `guarded_bor_tests.test_lazy_lend_abandoned`.

A lazy lend whose lender abandons its borrow and its inheritance: after `κ` ends, the
owner moves; the move settles the pending lend (it forces the stored contents, with the
bytes mask and the dead token, without the lender). -/
theorem test_lazy_lend_abandoned [OrdIncN (IResUR GF)] (s t : Nat) :
    ⊢ iprop(llftCtx (GF := GF) -∗ cc γm s t -∗ £ 6
      -∗ |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=>
           |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=>
           |={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=> ∃ t' : Nat, cc γm s t') := by
  iintro #LFT C Lc
  have hsp1 : (iprop(£ (6 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (5 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 5)).mp
  icases hsp1 $$ Lc with ⟨Pre, Lc⟩
  have hsp2 : (iprop(£ (5 : Nat)) : IProp GF) ⊢ iprop(£ (1 : Nat) ∗ £ (4 : Nat)) :=
    (lc_split (PROP := IProp GF) (n := 1) (m := 4)).mp
  icases hsp2 $$ Lc with ⟨Lc1, Lc4⟩
  imod (gmb_create_mask (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset))
      (↑Nllft : CoPset) s t (ndot_ne_disjoint nroot (by decide))) $$ C
    with ⟨%γ, %hb, #Inv, A, B⟩
  imod (llftl_begin ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) LawfulSet.union_subset_left)
    $$ LFT with ⟨%κ, Alive, #End⟩
  have hmono : (gmbA (GF := GF) (T := Nat) (W := Unit) γ s) ⊢
      iprop(|={(↑Nllft : CoPset) ∪ (↑gmbN : CoPset)}=>
        ((llftAlive (GF := GF) κ
            &&{(↑NllftG : CoPset)}&&> gmbA (T := Nat) (W := Unit) γ s)
          ∗ (llftDead κ ={(↑Nllft : CoPset)}=∗
              ▷ gmbA (GF := GF) (T := Nat) (W := Unit) γ s))) :=
    (wand_entails (share_timeless κ (gmbA (GF := GF) (T := Nat) (W := Unit) γ s))).trans
      (fupd_mask_mono LawfulSet.union_subset_left)
  imod hmono $$ A with ⟨#Ga, InhA⟩
  imod (llftl_borrow ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) κ
      (gmbBUniq (cce (GF := GF) γm) γ (fun _ => (iprop(True) : IProp GF)))
      LawfulSet.union_subset_left) $$ LFT [B] with ⟨Bor, -⟩
  · inext
    iapply gmb_b_uniq_intro (cce (GF := GF) γm) γ (fun _ => (iprop(True) : IProp GF)) t
      $$ B
    itrivial
  · imod (lc_zero (PROP := IProp GF)) with Lc0
    have hlend : ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) ∪ γ.gmb_bmask
        ⊆ (↑Nllft : CoPset) ∪ (↑gmbN : CoPset) := by
      rw [hb]
      intro x hx
      rcases LawfulSet.mem_union.mp hx with h | h
      · exact h
      · exact LawfulSet.mem_union.mpr (Or.inl h)
    imod (gmb_lend_guarded_lazy (cce (GF := GF) γm)
        ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) (llftAlive (GF := GF) κ) γ κ s 0
        iprop(∃ t : Nat, cc (GF := GF) γm s t)
        (fun _ => (iprop(True) : IProp GF)) hlend)
      $$ LFT Inv Ga Lc0 [Pre] Lc1 Lc4 Bor [] Alive [] [] with ⟨-, Alive⟩
    · iexact Pre
    · iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
    · iintro %t0 - C
      imodintro
      inext
      iexists t0
      iexact C
    · imodintro
      iintro ⟨%t0, C⟩ -
      imodintro
      iexists t0
      isplitl [C]
      · iexact C
      · itrivial
    · imodintro
      imod End $$ Alive with Dead
      imodintro
      inext
      imod Dead with #Dead
      imod InhA $$ Dead with >A
      imodintro
      imod (gmb_move (cce (GF := GF) γm) ((↑Nllft : CoPset) ∪ (↑gmbN : CoPset)) γ s
        hlend) $$ Inv A with ⟨%t', C, -⟩
      imodintro
      iexists t'
      iexact C

end GmbTests

end VerusBelt.Lifetime
