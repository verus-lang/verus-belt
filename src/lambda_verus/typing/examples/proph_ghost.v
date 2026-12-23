From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int unit value_ctx shr_bor ghost
  proph_ghost.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Prophecy variables of ghost values (vstd's [ProphecyGhost])

The body resolves three owned prophecy variables [p], [s], [t] (arguments) through two
shared ones [q], [r] and [w] ([typed_proph_ghost_resolve_dependent], [..._2], [..._3]), and a
fresh one [u] to a ghost constant ([typed_proph_ghost_new], [typed_proph_ghost_resolve]).
The specification gets the equations of the values (vstd's [value]) of [p], [s], [t]:

```
fn ex<'a>(tracked p: ProphecyGhost<int>, tracked s: ProphecyGhost<int>,
          tracked t: ProphecyGhost<int>,
          tracked q: &'a ProphecyGhost<int>, tracked r: &'a ProphecyGhost<int>,
          tracked w: &'a ProphecyGhost<int>)
    ensures p.value() == q.value() + 1, s.value() == q.value() + r.value(),
            t.value() == q.value() * r.value() - w.value()
{
    p.resolve_dependent(q, |x| x + 1);
    s.resolve_dependent_2(q, r, |x, y| x + y);
    t.resolve_dependent_3(q, r, w, |x, y, z| x * y - z);
    let tracked u = ProphecyGhost::<int>::new();
    u.resolve(5);
}
```
*)

Section proph_ghost_example.
  Context `{!typeG Σ}.

  Local Notation PGₛ := (proph_ghostₛ (intₛ i32)).
  Local Notation pg := (@proph_ghost_ty _ _ (intₛ i32)).

  Local Definition ex_b : expr := (
    GhostOp;;                     (* p.resolve_dependent(q, |x| x + 1) *)
    GhostOp;;                     (* s.resolve_dependent_2(q, r, |x, y| x + y) *)
    GhostOp;;                     (* t.resolve_dependent_3(q, r, w, |x, y, z| x * y - z) *)
    let: "u" := GhostOp in        (* let tracked u = ProphecyGhost::new() *)
    let: "g" := GhostOp in        (* ghost: 5 *)
    GhostOp;;                     (* u.resolve(5) *)
    jump: "return" [])%E.

  Local Definition ret_unit : predl_trans' [] unitₛ := λ post '-[], post ().

  Lemma ex_type ϝ κ (k p s t q r w: val) :
    ⊢ typed_body [] [κ ⊑ₗ [ϝ]; ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[κ ⊑ₗ [ϝ]; ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_unit]
        +[p ◁ᵥ pg; s ◁ᵥ pg; t ◁ᵥ pg; q ◁ᵥ &shr{κ} pg; r ◁ᵥ &shr{κ} pg; w ◁ᵥ &shr{κ} pg]
        (subst "return" k ex_b)
        (λ post '-[xp; xs; xt; yq; yr; yw], λ mask π,
          (vπ xp π = @vπ PGₛ yq.2 π + 1 ∧ vπ xs π = @vπ PGₛ yq.2 π + @vπ PGₛ yr.2 π ∧
           vπ xt π = @vπ PGₛ yq.2 π * @vπ PGₛ yr.2 π - @vπ PGₛ yw.2 π)%Z → post tt mask π)%type.
  Proof.
    (* [GhostOp] is unfolded, so that [simpl_subst] can reflect the body *)
    rewrite /ex_b /GhostOp. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq.
      { apply (typed_proph_ghost_resolve_dependent (𝔄:=intₛ i32) (𝔅:=intₛ i32) _ _ _ κ p q
          (λ x, x + 1)%Z).
        solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (typed_proph_ghost_resolve_dependent_2 (𝔄:=intₛ i32) (𝔅:=intₛ i32) (ℭ:=intₛ i32)
          _ _ _ κ κ s q r (λ x y, x + y)%Z);
          solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (typed_proph_ghost_resolve_dependent_3 (𝔄:=intₛ i32) (𝔅:=intₛ i32) (ℭ:=intₛ i32)
          (𝔇:=intₛ i32) _ _ _ κ κ κ t q r w (λ x y z, x * y - z)%Z); solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply (typed_proph_ghost_new _ _ _ (0%Z : ~~(intₛ i32))). }
      { solve_typing. } { reflexivity. }
      iIntros (u). simpl_subst.
      tyapply type_let. { apply (ghost_constant _ _ _ (int_ty i32) 5%Z). }
      { solve_typing. } { reflexivity. }
      iIntros (g). simpl_subst.
      tyapply type_seq. { apply (typed_proph_ghost_resolve _ _ _ u g (int_ty i32)). }
      { solve_typing. } { reflexivity. }
      ty_jump_ret with apply resolve_tctx_just.
    }
    intros post [xp [xs [xt [yq [yr [yw []]]]]]] mask π Hpost.
    rewrite /trans_upper /trans_tail /ret_unit /=. intros H1 H2 H3 xu Hu. apply Hpost.
    split; [done|]. split; [done|]. done.
  Qed.
End proph_ghost_example.

Print Assumptions ex_type.
