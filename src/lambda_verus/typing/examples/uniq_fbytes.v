From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor slice
  slice_uniq.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
From lrust.prophecy Require Import pbrel.
Set Default Proof Using "Type".

(** * The bytes of the final value of a unique borrow ([design_docs/byte-prophecies.md])

The flagship example of byte prophecies: for [x: &mut u32], the final bytes of the borrow
([uniq_bor_fbytes], the bytes component of its prophecy variable) are the bytes of a value
whose prophetic value is the final value of the borrow ([pbrel]). This is the byte constraint
of the borrow's prophecy variable, read with [uniq_bor_future_fbytes]
([typing/slice_uniq.v], from [uniq_own_future_fbytes] of [typing/uniq_bor.v]); its side
condition is that the byte constraint is inhabited at the metadata of the referent
([cbrel_inh], here [cbrel_inh_u32]: a [u32] has the bytes of [0]).

It is what a union needs of a reborrow of one of its fields ([design_docs/byte-prophecies.md],
§2): the lender of the union reads the bytes of the final value of the reborrow. *)

Section uniq_fbytes.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).

  (** The byte constraint of [u32] is inhabited: [0] has bytes. *)
  Lemma cbrel_inh_u32 (x: ~~u32ₛ) : cbrel_inh (𝔄:=u32ₛ) (syn_pmeta x).
  Proof.
    apply (cbrel_inh_int _ 0 x).
    have Hm := int_modulus_pos u32. rewrite /int_in_range /=. simpl in Hm. lia.
  Qed.

  Definition ret_uniq_u32 : predl_trans' [uniq_borₛ u32ₛ] (uniq_borₛ u32ₛ) :=
    λ post '-[x], post x.

  (*
  ```
  fn keep_fbytes(x: &mut u32) -> &mut u32 { x }
  ```
  The borrow is returned unresolved; the spec still promises that its final bytes are related
  to its final value.
  *)
  Definition keep_fbytes : expr := (jump: "return" ["x"])%E.

  Definition keep_fbytes_spec : predl_trans' [uniq_borₛ u32ₛ] (uniq_borₛ u32ₛ) :=
    λ post '-[x], λ mask π,
      pbrel (uniq_bor_future x π) (uniq_bor_fbytes x π) → post x mask π.

  Lemma keep_fbytes_type ϝ α (k vx: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} u32t] } ret_uniq_u32]
        +[vx ◁ᵥ &uniq{α} u32t]
        (subst "return" k (subst "x" vx keep_fbytes)) keep_fbytes_spec.
  Proof.
    rewrite /keep_fbytes. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* the bytes of the final value of x *)
      tyapply typed_body_tctx_incl.
      { apply (uniq_bor_future_fbytes _ _ α u32t); [solve_typing|apply cbrel_inh_u32]. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [x []] mask π. by rewrite /keep_fbytes_spec /ret_uniq_u32 /=.
  Qed.
End uniq_fbytes.
