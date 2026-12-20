/-
Port of `src/lambda_verus/lifetime/lifetime_special_tests.v` from the VerusBelt Rocq
development.
-/
module

public import Iris
public import VerusBelt.Lifetime.LifetimeFull

@[expose] public section

/-!
# `lifetime_special_tests` — tests of the special openings of the lifetime logic

Port of `src/lambda_verus/lifetime/lifetime_special_tests.v`: four tests of
`llftl_bor_acc_special`, `llftl_bor_idx_acc_guarded_later` and
`llftl_special_open_guard`.

## Porting notes

* Rocq's `Context `{!inG Σ (exclR unitO)}` is `[ElemG GF (constOF (Excl Unit))]`, and
  `own γ (Excl ())` is `iOwn (F := constOF (Excl Unit)) γ (Excl.excl ())`; it is
  abbreviated `exclTok γ` here (an `abbrev`, so reducible for instance search).  This is
  the same encoding `VerusBelt/Lifetime/GuardedBor.lean` uses for `gmb_tok`.
* Rocq's notations `@[κ]` / `[†κ]` are `llftAlive κ` / `llftDead κ` (see
  `VerusBelt/Lifetime/LifetimeFull/Lifetimes.lean`).
* `iInv "I" as ">Tok" "Hclose"` is `imod (Iris.inv_acc h) $$ I with ⟨>Tok, Hclose⟩`;
  `inv_acc`'s closing wand returns `True` rather than Rocq's `emp`, which is the same at
  an affine BI.
* **Two of the four tests carry `[OrdIncN (IResUR GF)]`** (approved deviation). Their Rocq
  proofs go through `llftl_bor_acc_special` / `llftl_reborrow` / `llftl_sep_join`, which in the
  Lean port carry that instance because iris-lean's `sep` is an *ordered* decomposition and
  `OrdIncN (IResUR GF)` is not synthesizable from the bundle interface. Discharge it at a
  concrete bundle with `VerusBelt.Guarding.Internal.ordIncN_iResUR`.

## Status

All four tests are present with faithful statements (each verified against the Rocq source
with `set_option pp.parens true in set_option pp.notation false in #check`), **all four are
proved, and the file has no `sorry`**.

* `test_idx_acc_guarded_later` and `test_special_guard_excl` are `sorryAx`-free.
* `test_special_close_end` and `test_special_reopen_reborrow` carry the approved
  `[OrdIncN (IResUR GF)]` premise described above.
-/

namespace VerusBelt.Lifetime

open Iris hiding box slice SliceName
open Iris.BI Iris.Std OFE Iris.Auth
open Iris.BI.BigSepS Iris.BI.BigSepL
open VerusBelt.Guarding
open VerusBelt.Guarding.Internal (AuthCF)
open VerusBelt.Guarding.Lib (slice box)
open VerusBelt.Lifetime.Internals hiding LlftLogicGS Nllft NllftG NllftUsr NllftUsr2 NllftO

local stepindex Nat

section SpecialTests

variable {GF : BundledGFunctors} [L : LlftLogicGS GF] [InvGS GF]
variable [ElemG GF (constOF (Excl Unit))]

local bi (IProp GF)

/-- Rocq's `own γ (Excl ())` at `inG Σ (exclR unitO)`. -/
abbrev exclTok (γ : GName) : IProp GF :=
  iOwn (F := constOF (Excl Unit)) γ (Excl.excl ())

omit L [InvGS GF] in
/-- `own γ (Excl ()) ∗ own γ (Excl ()) ⊢ False` — Rocq's
`iDestruct (own_valid_2 with "A B") as %[]`. -/
private theorem exclTok_excl (γ : GName) :
    iprop(exclTok (GF := GF) γ ∗ exclTok γ) ⊢ (iprop(False) : IProp GF) :=
  (Iris.iOwn_cmraValid_op (F := constOF (Excl Unit))).trans
    (internalCmraValid_discrete.mp.trans
      (pure_false (fun hv => ORA.not_valid_excl_op_left hv)).mp)

/-- `↑NllftUsr ⊆ ↑NllftUsr ∪ ↑NllftUsr2`, the mask at which the user invariant of
`test_special_close_end` is opened. -/
private theorem nllftUsr_sub_usr_usr2 :
    (↑NllftUsr : CoPset) ⊆ (↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset) :=
  LawfulSet.union_subset_left


/-- `lifetime_special_tests.test_special_close_end`.

Open specially, close with changed contents, end the lifetime, and get the inheritance.
The back-map gets the token back from a user invariant in `NllftUsr`, through a handshake
with an exclusive key: the pattern of the lend (L3) of `guarded_bor.v`. **Deviation from Rocq (approved):** carries `[OrdIncN (IResUR GF)]`, which the Rocq statement
does not. iris-lean's `sep` is an *ordered* decomposition, so Split-Own genuinely needs it and
`OrdIncN (IResUR GF)` is not synthesizable from the bundle interface; it reaches here through
`llftl_bor_acc_special` / `guards_and_point`. Discharge it at a concrete bundle with
`VerusBelt.Guarding.Internal.ordIncN_iResUR`. -/
theorem test_special_close_end [OrdIncN (IResUR GF)]
    (P Q : IProp GF) (κ : Lft) (γ : GName) (hne : κ ≠ llftEmpty) :
    ⊢ iprop(llftCtx (GF := GF) -∗ (▷ P) -∗ llftAlive κ -∗ exclTok γ
      -∗ (P -∗ Q) -∗ (Q -∗ P)
      -∗ |={(↑Nllft : CoPset)}=>
           |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=> |={(↑Nllft : CoPset)}=> ▷ P) := by
  iintro #ctx HP Alive Key PQ QP
  imod (llftl_borrow (↑Nllft : CoPset) κ P (fun _ hx => hx)) $$ ctx HP with ⟨Bor, Inh⟩
  imod (llftl_bor_acc_special (↑Nllft : CoPset) P κ (fun _ hx => hx)) $$ ctx Bor Alive
    with ⟨HP, Tok, Close⟩
  imod (Iris.inv_alloc NllftUsr (↑Nllft : CoPset)
      iprop(specialOpen (GF := GF) κ ∨ exclTok γ)) $$ [Tok]
    with #I
  · inext
    ileft
    iexact Tok
  · ihave Cl := Close $$ %Q
    imod Cl $$ [Key QP PQ HP] with ⟨Bor, Alive⟩
    · isplitr [PQ HP]
      · inext
        iintro ⟨HQ, -⟩
        imod (Iris.inv_acc (E := ((↑NllftUsr : CoPset) ∪ (↑NllftUsr2 : CoPset)))
            nllftUsr_sub_usr_usr2) $$ I with ⟨Inv, Hc⟩
        icases Inv with (>T | >K)
        · imod Hc $$ [Key] with -
          · inext
            iright
            iexact Key
          · imodintro
            isplitl [HQ QP]
            · inext
              iapply QP $$ HQ
            · iexact T
        · iexfalso
          iapply exclTok_excl γ
          isplitl [Key]
          · iexact Key
          · iexact K
      · inext
        iapply PQ $$ HP
    · imodintro
      imod (llftl_end' κ hne) $$ ctx Alive with End
      imodintro
      inext
      imod End with #Dead
      imodintro
      iapply Inh $$ Dead

omit [ElemG GF (constOF (Excl Unit))] in
/-- `lifetime_special_tests.test_idx_acc_guarded_later`.

An indexed borrow opened through a guard of its lifetime with laters, paid in advance by
credits; closed; then the lifetime ends and the contents are inherited. -/
theorem test_idx_acc_guarded_later (P : IProp GF) (κ : Lft) (hne : κ ≠ llftEmpty) :
    ⊢ iprop(llftCtx (GF := GF) -∗ (▷ P) -∗ llftAlive κ -∗ £ 2
      -∗ |={(↑Nllft : CoPset)}=>
           |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=> |={(↑Nllft : CoPset)}=> ▷ P) := by
  iintro #ctx HP Alive Lc
  imod (llftl_borrow (↑Nllft : CoPset) κ P (fun _ hx => hx)) $$ ctx HP with ⟨Bor, Inh⟩
  icases (llftl_bor_idx (GF := GF) κ P).mp $$ Bor with ⟨%i, #Bi, Tok⟩
  ihave #G : (llftAlive (GF := GF) κ &&{(↑NllftG : CoPset); 2}&&> llftAlive κ) $$ []
  · iapply lguards_weaken_later (llftAlive (GF := GF) κ) (llftAlive κ)
      (↑NllftG : CoPset) 0 2 (by omega)
    iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
  · imod (llftl_bor_idx_acc_guarded_later (↑Nllft : CoPset) (llftAlive (GF := GF) κ) κ i P
        2 (fun _ hx => hx)) $$ ctx Bi Tok G Lc Alive with ⟨HP, Close⟩
    imod Close $$ HP with ⟨-, Alive⟩
    imodintro
    imod (llftl_end' κ hne) $$ ctx Alive with End
    imodintro
    inext
    imod End with #Dead
    imodintro
    iapply Inh $$ Dead


omit [ElemG GF (constOF (Excl Unit))] in
/-- `lifetime_special_tests.test_special_reopen_reborrow`.

After a special opening and closing, reopen the borrow normally, close it again, reborrow
it, and then end the lifetime. **Deviation from Rocq (approved):** carries `[OrdIncN (IResUR GF)]`, which the Rocq statement
does not. iris-lean's `sep` is an *ordered* decomposition, so Split-Own genuinely needs it and
`OrdIncN (IResUR GF)` is not synthesizable from the bundle interface; it reaches here through
`llftl_bor_acc_special` / `guards_and_point`. Discharge it at a concrete bundle with
`VerusBelt.Guarding.Internal.ordIncN_iResUR`. -/
theorem test_special_reopen_reborrow [OrdIncN (IResUR GF)]
    (P : IProp GF) (κ : Lft) (hne : κ ≠ llftEmpty) :
    ⊢ iprop(llftCtx (GF := GF) -∗ (▷ P) -∗ llftAlive κ
      -∗ |={(↑Nllft : CoPset)}=>
           |={(↑Nllft : CoPset)}[(∅ : CoPset)]▷=> |={(↑Nllft : CoPset)}=> ▷ P) := by
  iintro #ctx HP Alive
  imod (llftl_borrow (↑Nllft : CoPset) κ P (fun _ hx => hx)) $$ ctx HP with ⟨Bor, Inh⟩
  imod (llftl_bor_acc_special (↑Nllft : CoPset) P κ (fun _ hx => hx)) $$ ctx Bor Alive
    with ⟨HP, Tok, Close⟩
  -- close with the token as part of the new contents
  ihave Cl := Close $$ %iprop(P ∗ specialOpen (GF := GF) κ)
  imod Cl $$ [HP Tok] with ⟨Bor, Alive⟩
  · isplitr
    · inext
      iintro ⟨PT, -⟩
      icases PT with ⟨HP2, >T⟩
      imodintro
      isplitl [HP2]
      · iexact HP2
      · iexact T
    · inext
      isplitl [HP]
      · iexact HP
      · iexact Tok
  · -- a normal opening
    imod (llftl_bor_acc (↑Nllft : CoPset) iprop(P ∗ specialOpen (GF := GF) κ) κ
        (fun _ hx => hx)) $$ ctx Bor Alive with ⟨PT, Close⟩
    ihave Cl2 := Close $$ %iprop(P ∗ specialOpen (GF := GF) κ)
    imod Cl2 $$ [PT] with ⟨Bor, Alive⟩
    · isplitr [PT]
      · inext
        iintro ⟨PT2, -⟩
        imodintro
        iexact PT2
      · iexact PT
    · -- a reborrow
      imod (llftl_reborrow (↑Nllft : CoPset) κ κ iprop(P ∗ specialOpen (GF := GF) κ)
        (fun _ hx => hx)) $$ ctx [] Bor with ⟨Bor2, Back⟩
      · iunfold llftIncl
        iapply guards_refl (↑NllftG : CoPset) (llftAlive (GF := GF) κ) 0
      · imod (llftl_sep_split (↑Nllft : CoPset) P (specialOpen (GF := GF) κ) κ
            (fun _ hx => hx)) $$ ctx Bor2 with ⟨Bor2, Bor3⟩
        imod (llftl_sep_join (↑Nllft : CoPset) P (specialOpen (GF := GF) κ) κ
            (fun _ hx => hx)) $$ ctx Bor2 Bor3 with Bor2
        imodintro
        imod (llftl_end' κ hne) $$ ctx Alive with End
        imodintro
        inext
        imod End with #Dead
        imodintro
        iapply Inh $$ Dead

/-- `lifetime_special_tests.test_special_guard_excl`.

A client-style use of the guard law: the token is stored in an `NllftUsr` invariant, and
an owned exclusive resource that is guarded by `llftAlive κ` gives a contradiction
(cf. the move (L1) of `guarded_bor.v`, in state `Out κ`). -/
theorem test_special_guard_excl (E : CoPset) (γ : GName) (κ : Lft)
    (hmask1 : (↑NllftUsr : CoPset) ⊆ E)
    (hmask2 : (↑NllftG : CoPset) ∪ (↑NllftO : CoPset) ⊆ E \ (↑NllftUsr : CoPset)) :
    ⊢ iprop(llftCtx (GF := GF) -∗ Iris.inv NllftUsr (specialOpen (GF := GF) κ)
      -∗ (llftAlive (GF := GF) κ
            &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> exclTok γ)
      -∗ exclTok γ ={E}=∗ False) := by
  iintro #ctx #I #G Own
  imod (Iris.inv_acc (E := E) hmask1) $$ I with ⟨>Tok, Hclose⟩
  ihave #SG : (specialOpen (GF := GF) κ
      &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> llftAlive κ) $$ []
  · iapply llftl_special_open_guard κ $$ ctx
  · ihave #SG2 : (specialOpen (GF := GF) κ
        &&{(↑NllftG : CoPset) ∪ (↑NllftO : CoPset)}&&> exclTok γ) $$ []
    · iapply guards_transitive ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset))
        (specialOpen (GF := GF) κ) (llftAlive κ) (exclTok γ) $$ SG G
    · imod (guards_and_pers_with_excl (specialOpen (GF := GF) κ) (exclTok γ) (exclTok γ)
          (iprop(False) : IProp GF) (exclTok γ) (E \ (↑NllftUsr : CoPset))
          ((↑NllftG : CoPset) ∪ (↑NllftO : CoPset)) 0 hmask2)
        $$ [] SG2 SG2 Tok Own with J
      · imodintro
        iintro ⟨A, B⟩
        iexfalso
        iapply exclTok_excl γ
        isplitl [A]
        · icases A with ⟨A1, -⟩
          iexact A1
        · iexact B
      · simp only [BIBase.laterN, Nat.repeat]
        imod J with ⟨-, -, Hfalse⟩
        iexfalso
        iexact Hfalse

end SpecialTests

end VerusBelt.Lifetime
