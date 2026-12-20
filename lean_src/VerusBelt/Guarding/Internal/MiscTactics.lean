/-
Port of `src/guarding/internal/misc_tactics.v` from the VerusBelt Rocq development.
-/
module

public import Iris

@[expose] public section

/-!
# `guarding.internal.misc_tactics`

The Rocq file contains a single `Tactic Notation`:

```coq
Tactic Notation "full_generalize" constr(t) "as" simple_intropattern(name) :=
  let EQ := fresh in
  let name1 := fresh in
  assert (exists x , x = t) as EQ by (exists t; trivial); destruct EQ as [name1];
    try (rewrite <- EQ);
    (repeat match reverse goal with
    | [H : context[t] |- _ ] => rewrite <- EQ in H
    end); clear EQ; try (clear name); rename name1 into name.
```

i.e. "replace the term `t` by a fresh opaque variable `name`, everywhere — in the
goal *and in every hypothesis* — and then forget the defining equation".

Lean 4 has this built in: `generalize h : t = x` abstracts `t` in the goal, and
the `at` form generalizes in hypotheses too. `full_generalize` is therefore
provided here only as a thin wrapper so that ported proofs can keep the Rocq
spelling.
-/

namespace VerusBelt.Guarding.Internal

open Lean Elab Tactic

/-- `full_generalize t as x` replaces the term `t` by a fresh opaque local `x`
throughout the goal and all hypotheses, discarding the defining equation.

This is the Lean counterpart of Rocq's `full_generalize` from
`guarding/internal/misc_tactics.v`. Prefer plain `generalize h : t = x` in new
proofs; this wrapper exists to keep ported proof scripts recognisable. -/
macro "full_generalize " t:term " as " x:ident : tactic =>
  `(tactic| (generalize hgen : $t = $x at *; clear hgen))

end VerusBelt.Guarding.Internal
