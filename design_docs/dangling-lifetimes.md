# Function types with dangling lifetimes (`#[may_dangle]`)

Design pass, no proofs. Written against `memory-model` at c004569. Paths `typing/…` are
`src/lambda_verus/typing/…`. The open decisions are collected in §7 and the soundness and
provability flags in §8.

## 0. The request

> function types where some of the lifetime arguments may "dangle", i.e., they are not required
> to be alive when the function is called

This is the analogue of Rust's dropck eyepatch (RFC 1327,
`unsafe impl<#[may_dangle] T> Drop for Box<T>`). The drop glue of `Box<&'a T>` may run after
`'a` has ended, because the impl promises to use the `T` data only by dropping it. A motivating
use is the drop machinery (`design_docs/droppable-borrows.md`, the "Drops" section of
`interface.md`): a drop function that receives `&uniq_droppable{κ} (box_ty (&shr{α} int))` after
`α` has ended.

MiniRust has neither lifetimes nor a drop terminator. Drop elaboration happens before MiniRust,
and its output is ordinary calls (`~/minirust/spec/lang`: no `Drop` statement). So MiniRust
does not constrain this design. It is only about the typing of calls.

## 1. Current state

### 1.1 How a function type is stated

- `fn_params` (`function.v:45`) has the fields `fp_E_ex: lft → elctx` (extra assumptions, as a
  function of the function lifetime `ϝ`), `fp_ityl` (argument types), `fp_oty` (result type)
  and `fp_atomic_state`.
- The lifetime and type parameters of a function are quantified by `fp: A → fn_params 𝔄l 𝔅`
  (`function.v:111`). The parameter `y: A` is, e.g., a lifetime `κ` (`fn<κ>(…)`) or a tuple
  `'(κ, α)`. The argument types are functions of `y`.
- `fp_E fp ϝ` (`function.v:57-59`) is the external lifetime context of the body:

  ```coq
  fp.(fp_E_ex) ϝ ++ tyl_E fp.(fp_ityl) ++ tyl_outlives_E fp.(fp_ityl) ϝ ++
  fp.(fp_oty).(ty_E) ++ ty_outlives_E fp.(fp_oty) ϝ
  ```

  - `tyl_outlives_E tyl ϝ` (`type.v:1071`) is `ϝ ⊑ₑ α` for **every** `α ∈ ty_lfts` of every
    argument type. These are the *implied bounds*.
  - `tyl_E` (`type.v:1069`) collects the well-formedness constraints `ty_E` of the argument
    types. For example, `&shr{κ} ty` has `ty_E ty ++ ty_outlives_E ty κ` (`shr_bor.v:69`), and
    `&uniq_droppable{κ} ty` has the same (`uniq_drop.v:66`).
  - `ty_E` is used nowhere else: grep finds only `fp_E` and the fixpoint/NE plumbing
    (`fixpoint.v:34`, `type.v:1231…1599`).
- The ownership of `fn u fp spec` (`function.v:111-122`) is a persistent, guarded Löb
  hypothesis:

  ```coq
  ∀ y ϝ k ku wl, typed_body (fp_E (fp y) ϝ) [ϝ ⊑ₗ []] (InvCtx [] ϝ _) (fn_cctx u ϝ _ oty k ku)
                   (wl ◁ᵥ ityl) body (fn_spec_opt (spec _))
  ```

  So the body is checked for **every** instantiation `y` and every `ϝ`, with `ϝ` alive (it is
  the only element of `L`). Everything the body knows about the liveness of other lifetimes
  comes from `ϝ ⊑ₑ α ∈ fp_E`.
- `type_fnrec` / `type_fn` (`function.v:449, 475`) introduce exactly this premise.
- Function pointers (`fn_ptr.v`) wrap the same type: `fn_ptr_ty (fn u fp spec)`, with
  `type_letcall_ptr` (`fn_ptr.v:169`) having the same premises as `type_letcall`.
- There is no subtyping between function types. `type_incl` (`type.v:1995`) would need
  `ty_lft ty' ⊑ ty_lft ty`, which is trivial for `fn`, whose `ty_lfts` is `[]`.

### 1.2 Where liveness of lifetime arguments is required at the call

`type_call` (`function.v:335`), `type_call_unwind` (`:370`), `type_letcall` (`:410`) and
`type_letcall_ptr` (`fn_ptr.v:169`) all have:

1. `Forall (lctx_lft_alive E L) L.*1.*1`: the caller's *local* lifetimes are alive. This is
   always provable, because a lifetime is removed from `L` when it ends (`type_endlft`,
   `programs.v:274`).
2. `∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E (fp x) ϝ)`: from the caller's
   facts and from `ϝ ⊑ κ` for every caller-local `κ`, the caller must prove **all** of
   `fp_E (fp x) ϝ`. Because of `tyl_outlives_E`, that includes `ϝ ⊑ α` for every lifetime `α`
   of every argument type. **This is the only place where a call needs the lifetimes of the
   arguments to be alive.**

In the semantic proof `type_call_iris'` (`function.v:221`), `ϝ` is a fresh lifetime
(`llftl_begin'`, line 246). The caller's `L` is lent to `ϝ` (`llftl_borrow_shared`), and
`fp_E` is used only through the premise `ToEfp ϝ` (line 251). The proof is parametric in what
`fp_E` is.

### 1.3 Values of types with dead lifetimes already exist and can be held

- `resolve_unblock_tctx_cons_keep` (`type_context.v:350`): `type_endlft` keeps the context
  elements unchanged. After `Endlft` of `α`, values of types mentioning `α` remain in `T`.
- None of the following needs a lifetime of the type to be alive:
  - holding or moving a value: `type_move_place_instr` (`place_own.v:417`) has no liveness
    premise;
  - dropping it from the context: `tctx_incl_resolve_head` (`type_context.v:258`);
  - resolving it trivially: `resolve_just`, `resolve_keep_just` (`type.v:1953, 1942`);
  - forgetting it into `uninit`: `type_forget_oplace_uninit(_gen)_instr`
    (`place_forget.v:399`, `place_forget_gen.v:331`);
  - boxing and unboxing: `tctx_own_to_oplace`, `tctx_unfold/fold_oplace_own`
    (`place_own.v:71, 220, 231`);
  - freeing: `type_drop_oplace_instr` with `lty_resolve_just` (`place_resolve.v:1925, 673`),
    and `type_delete_own_uninit_instr` (`drop_box.v`);
  - taking a droppable borrow: `type_borrow_droppable_place_instr` (`uniq_drop.v:215`, "at a
    lifetime α that need not be alive", with no premise on `ty`);
  - moving out of a droppable borrow: `type_udrop_move_instr` (`uniq_drop.v:162`) needs only
    the *borrow's* lifetime `κ` alive.
- These do need the lifetime:
  - reading or sharing through `&shr{κ}`: `ghost_unfold_vplace_shr`,
    `type_unfold_vplace_shr_instr`, … (`place_pshr.v:1084-1171`);
  - reads with a `pctx_alv` premise (`place_read.v:1679`);
  - unique-borrow place rules (`place_puniq.v:154…`);
  - creating a unique borrow: `type_borrow_place_instr` needs
    `elctx_sat E L (ty_outlives_E ty α)` (`place_puniq.v:1684`);
  - `uniq_resolve` (`uniq_bor.v:372`, premise `lctx_lft_alive E L κ`);
  - calls of non-dangling functions (§1.2).

**Consequence (an observation, not a new rule).** At the *caller* level, dropping a
`Box<&'a i32>` after `'a` has ended already works today. The caller forgets the pointee into
`uninit` first, and then calls `drop_box_fn_ty lm`, whose argument
`&uniq_droppable{κ} (box_ty (uninit lm))` mentions only `κ` (examples/drop_box.v is exactly
this pattern, with `int` in place of `&shr{α} int`). What does **not** work is a drop
function (or any function) whose *argument type* still mentions `α`. That is what drop glue of
generic containers needs (§5.2), and it is what `#[may_dangle]` is about.

### 1.4 Why `&uniq{κ}` cannot be the argument of a dangling drop

The ownership of `&uniq{κ} ty` keeps `κ ⊑ ty_lft ty` persistently. This is the `#In` of
`uniq_resolve` (`uniq_bor.v:376`; `move-no-alive.md` §1: "the uniq node keeps … the persistent
`κ ⊑ ty_lft ty`"). Creating it requires `ty_outlives_E ty κ` (`place_puniq.v:1684`). So a
`&uniq{κ} (… α …)` with `κ` alive implies that `α` is alive. It cannot be formed after `α`
ends (Rust's `&'b mut Box<&'a T>` likewise needs `'a: 'b`).

`&uniq_droppable{κ} ty` does **not** keep that inclusion (`uniq_drop.v:59-71`;
droppable-borrows.md §10, S4 and S5: "the droppable borrow does not carry `α ⊑ ty_lft ty`").
Only its `ty_E` mentions `ty_outlives_E ty κ`, and `ty_E` is only an assumption handed to
callees. It is the VerusBelt counterpart of `drop_in_place`'s `*mut T`. Dangling drop
functions therefore take `&uniq_droppable`.

## 2. What "dangling" means semantically

The callee gets **no** fact about a dangling lifetime `α`: no `ϝ ⊑ α`, no `κ ⊑ α`, nothing
else that could make `@[α]` derivable. The arguments are still *owned*. Their `ty_gho_own` is
in the context as `wl ◁ᵥ ty`, and every type predicate is valid whatever the state of the
lifetimes. In the RustBelt model, ownership never asserts liveness. Liveness is obtained only
from tokens, which come from `L`/`E`.

What a callee can do with an owned value whose type mentions a dangling `α` is exactly what
the rules without an `α` premise allow (§1.3):

| operation | usable with `α` dangling? | why |
|---|---|---|
| hold, move, pass on to a function where `α` also dangles | yes | no liveness premise |
| `resolve_just` / `resolve_keep_just` / leak (`tctx_incl_resolve_head`) | yes | `type.v:1942-1956` |
| forget into `uninit`, free boxes (`type_drop_oplace_instr` + `lty_resolve_just`) | yes | no lifetime premise |
| droppable borrow of a place holding it; `type_udrop_move_instr` | yes (needs only the borrow's lifetime `κ`) | `uniq_drop.v:162, 215` |
| raw bytes, `uninit`, box deallocation | yes | the types have no lifetimes, or the rules do not ask |
| read or share through `&shr{α}`; reborrow or resolve `&uniq{α}` (`uniq_resolve`) | **no** | `lctx_lft_alive`/`lctx_lft_incl` premises (§1.3) |
| call a function whose implied bounds include `α` | **no** | §1.2 premise 2 |
| `ty_shr` / `ty_share` at some `κ` | only with `κ ⊑ ty_lft ty`, i.e. not | `type.v:653` |

**Prophecies.** A callee can only `resolve_just` a `&uniq{α}` with `α` dangling, so it learns
nothing about the final value. This costs the caller nothing: the lender of a unique borrow
resolves the prophecy with its controller at `[†α]` (comment at `uniq_bor.v:119-125`;
droppable-borrows.md §1.1). Leaking a borrow is sound.

`Copy`, `Send` and `Sync`:
- `fn` is `Send` and `Sync` for every `fp` (`function.v:157, 161`), and `fn_ptr_ty` is `Copy`.
  Dangling does not change any of this, because it changes only `fp_E`.
- `Copy` of the arguments does not matter: copying a `&shr{α}` out of an owned place has no
  `α` premise, but reading *through* it does.

## 3. Proposed definitions

### 3.1 The design: an explicit live list instead of implied bounds

Add one field to `fn_params`. `None` keeps today's implied bounds. `Some κs` says that exactly
the lifetimes `κs` are live (`ϝ ⊑ κ` for each). All other lifetimes of the argument and result
types dangle, and no `ty_E` constraint is assumed.

```coq
Record fn_params := FPg {
  fp_E_ex: lft → elctx;
  fp_ityl: typel 𝔄l;
  fp_oty: type 𝔅;
  fp_atomic_state: invctx_atomic_state;
  (* [None]: the implied bounds of the argument and result types; [Some κs]: only
     [ϝ ⊑ κ] for [κ ∈ κs], the other lifetimes of the types may be dead at the call *)
  fp_live: option (list lft)
}.

Notation FP E ityl oty at := (FPg E ityl oty at None).
Notation FPlive E κs ityl oty at := (FPg E ityl oty at (Some κs)).

Definition fp_E (fp: fn_params) ϝ : elctx :=
  fp.(fp_E_ex) ϝ ++
  match fp.(fp_live) with
  | None => tyl_E fp.(fp_ityl) ++ tyl_outlives_E fp.(fp_ityl) ϝ ++
            fp.(fp_oty).(ty_E) ++ ty_outlives_E fp.(fp_oty) ϝ
  | Some κs => (λ κ, ϝ ⊑ₑ κ) <$> κs
  end.

Definition fn_params_dist n fp fp' : Prop :=
  (∀ϝ, fp.(fp_E_ex) ϝ = fp'.(fp_E_ex) ϝ) ∧ fp.(fp_live) = fp'.(fp_live) ∧
  fp.(fp_ityl) ≡{n}≡ fp'.(fp_ityl) ∧ fp.(fp_oty) ≡{n}≡ fp'.(fp_oty).
```

- With `None`, `fp_E` reduces by `simpl` to exactly today's list. The `match` is on a
  constructor, so it is the same term after `cbn`, and `spawn.v:125, 199`
  (`unfold fp_E; simpl`) and every `solve_typing` goal behave as before.
- With `Some κs`, the list is a concrete `map` over the user's variables. It never needs to
  decide equality of abstract lifetimes (see F3 in §8 for why this matters).
- `fp_E_ex` can still add anything, for example `ϝ ⊑ₑ β` for a type-internal lifetime, or a
  well-formedness fact `κ ⊑ₑ β` between live lifetimes. A lifetime mentioned there is
  thereby *not* dangling, because the caller must prove the fact.

Surface syntax (the `fn↯` variants are the same):

```coq
Notation "fn< p > ( 'live' κs ; E ; ity , .. , ity' ) → oty" :=
  (fn false (λ p, FPlive E%EL κs (ity%T +:: .. (+[ity'%T]) ..) oty%T AtomicClosed))
  (at level 99, p pattern, oty at level 200) : lrust_type_scope.
```

Example: `fn<'(κ, α)>(live [κ]; ∅; &uniq_droppable{κ} (box_ty (&shr{α} int))) → ()` is
callable whether `α` is alive or not.

### 3.2 Rules: no new call rules

`fn`, `type_fnrec`, `type_fn`, `type_call_iris'`, `type_call`, `type_call_unwind`,
`type_letcall` and `type_letcall_ptr` keep their statements. They are already stated in terms
of `fp_E (fp x) ϝ`, and their proofs only pass `fp_E` through (F1). For a live-list function,
the caller's premise 2 becomes, by computation:

```coq
∀ϝ, elctx_sat (map (λ κ, ϝ ⊑ₑ κ) L.*1.*1 ++ E) L (fp_E_ex (fp x) ϝ ++ map (λ κ, ϝ ⊑ₑ κ) κs)
```

So only the live lifetimes `κs` need to be alive, and the dangling ones are not mentioned.

Simplification lemma (`by reflexivity`, for rewriting in callee proofs):

```coq
Lemma fp_E_live E κs ityl oty at ϝ :
  fp_E (FPlive E κs ityl oty at) ϝ = E ϝ ++ ((λ κ, ϝ ⊑ₑ κ) <$> κs).
```

### 3.3 Function subtyping by the lifetime context (optional, S6)

A body typed under fewer assumptions is also typed under more. So a dangling function can be
used where a function with implied bounds is expected:

```coq
Lemma fn_subtype_E {A 𝔄l 𝔅 ℭ} u (fp fp': A → fn_params 𝔄l 𝔅) (spec: fn_spec 𝔄l 𝔅 ℭ) E L :
  (∀y, (fp' y).(fp_ityl) = (fp y).(fp_ityl) ∧ (fp' y).(fp_oty) = (fp y).(fp_oty) ∧
       (fp' y).(fp_atomic_state) = (fp y).(fp_atomic_state)) →
  (∀y ϝ, elctx_interp (fp_E (fp' y) ϝ) -∗ elctx_interp (fp_E (fp y) ϝ)) →
  subtype E L (fn u fp spec) (fn u fp' spec) idₛ.

Lemma tctx_fn_weaken_E … : tctx_incl E L +[p ◁ᶠ fn u fp spec] +[p ◁ᶠ fn u fp' spec] id.
```

- Proof: `type_incl` (`type.v:1995`). `ty_lft` of both sides is `static`. The ownership
  implication is under `▷ □ ∀ y ϝ …`. `typed_body` is antitone in `E`: it takes
  `elctx_interp E` as a hypothesis (`programs.v:15-19`), which is persistent.
- `fp_E` facts that are not purely structural are not decidable, so the second premise is
  proved per use (for `live [κ]` against the implied bounds of `&uniq_droppable{κ} ty`, it is
  the head of `tyl_outlives_E`).
- Covariance of `fn_ptr_ty` in its function type (through `fun_own`, `type_context.v:98`) is
  left out of S6; it is D4 (b), done afterwards (§10).

## 4. Drop-function vocabulary

```coq
(* typing/drop_box.v, "Drops" section *)
Definition drop_spec {𝔄} : fn_spec [at_thin_ptrₛ 𝔄] unitₛ unitₛ :=
  λ _ post _ '-[_], λ mask π, post () mask π.

(* a drop function of [ty] that does not need the lifetimes of [ty]: [#[may_dangle]] *)
Definition drop_fn_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn<κ>(live [κ]; ∅; &uniq_droppable{κ} ty) → ())%T drop_spec.

(* a drop function that may need them (a [Drop] impl without [#[may_dangle]]) *)
Definition drop_fn_live_ty {𝔄} (ty: type 𝔄) : type (exec_funₛ unitₛ) :=
  (fn<κ>(∅; &uniq_droppable{κ} ty) → ())%T drop_spec.
```

- `ty` is a Coq parameter of the function type. Its lifetimes are fixed lifetimes, not
  parameters of the function. In `drop_fn_ty ty` none of them is in the live list, so this is
  `#[may_dangle] T` with `T := ty`. In `drop_fn_live_ty ty`, the implied bounds give
  `ϝ ⊑ ty_lft ty` and `κ ⊑ ty_lft ty`.
- `drop_fn_ty ty` is a subtype of `drop_fn_live_ty ty` by `fn_subtype_E`: `live [κ]` is the
  head `ϝ ⊑ κ` of `tyl_outlives_E`.
- `drop_box_fn_ty lm` (`drop_box.v:96`) is unchanged. It equals `drop_fn_live_ty` at
  `box_ty (uninit lm)`, whose only lifetime is `κ`, and is equivalent to `drop_fn_ty` there.
  If the user prefers (D5), it can be restated as `drop_fn_ty (box_ty (uninit lm))`; the proof
  is the same.

## 5. Examples

### 5.1 A dangling box drop that forgets the pointee (`Box<&'a i32>`)

```coq
(* frees a box and forgets its pointee: the drop glue of [Box<T>] for a [T] without drop
   glue (e.g. [&'a i32]) *)
Definition drop_box_forget_fn {𝔄} `{!Sized 𝔄} (ty: type 𝔄) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
    drop_boxes (OfTy ty) "bx";; new_delete.delete [ #(ty_bsize ty); #(ty_align ty); "bx"];;
    let: "r" := MkTuple [] in return: ["r"].

Lemma drop_box_forget_fn_type {𝔄} `{!Sized 𝔄} (ty: type 𝔄) :
  lty_freeb (OfTy ty) = true →
  typed_val (drop_box_forget_fn ty) (drop_fn_ty (box_ty ty)) (drop_box_forget_fn ty, ()).
```

The body is typed under `E = [ϝ ⊑ₑ κ]`, `L = [ϝ ⊑ₗ []]`:

1. `type_udrop_move_instr` on `b ◁ᵥ &uniq_droppable{κ} (box_ty ty)`. It needs
   `syn_nocell (boxₛ 𝔄) = true` (`prophecy/syn_type.v:1372`: always) and `lctx_lft_alive E L κ`
   (`lctx_lft_alive_external` from `ϝ ⊑ₑ κ` and `ϝ ∈ L`). This gives `bx ◁ᵥ box_ty ty`.
2. `tctx_own_to_oplace` (`place_own.v:71`) gives `bx ◁ₗown{n} OfTy ty`.
3. `type_drop_oplace_instr` (`place_resolve.v:1925`) with `lty_resolve_just`: it frees the box
   and forgets `ty`'s ownership.
4. `type_val_unit_instr` and `type_jump` to `fn_cctx_ret`.

No step mentions `ty_lft ty`. Instantiated at `ty := &shr{α} (int_ty i32)` (any `α`), this is
the drop glue of `Box<&'a i32>` with `'a` dangling.

**Caller with `α` unconstrained** (example file `typing/examples/dangle.v`):

```coq
Lemma drop_box_ref_after_type ϝ α (k vx: val) :
  ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
      [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ ()]} ret_unit]
      +[vx ◁ᵥ own_ty PTR_SIZE (box_ty (&shr{α} (int_ty i32)))]
      (subst "return" k (subst "x" vx drop_box_ref_after))
      (λ post '-[_], λ mask π, post () mask π).
```

- `E = []`: nothing is known about `α`, which models `'a` having ended. `drop_box_ref_after`
  is the program of `examples/drop_box.v` without the forget step: `Newlft`; `&ᵘ "x"` by
  `type_borrow_droppable_place_instr` at `κ`; `letcall` of
  `drop_box_forget_fn (&shr{α} int)` at `κ`; `Endlft`; `unblock_tctx_oplace`; free the slot.
- The call premise is `elctx_sat (ϝ' ⊑ₑ ϝ :: ϝ' ⊑ₑ κ :: []) _ [ϝ' ⊑ₑ κ]`, which is trivial.
- With `drop_fn_live_ty` instead, the premise would contain `κ ⊑ₑ α` (`ty_E` of
  `uniq_drop_ty`, `uniq_drop.v:66`) and `ϝ' ⊑ₑ α` (`tyl_outlives_E`). Neither can be proved
  from `E = []`, so the example would not type-check. This is the negative test that shows
  what the feature adds.

### 5.2 Generic box drop glue with a dangling element drop (`Box<T>`, composed)

```coq
Definition drop_box_glue_fn {𝔄} (ty: type 𝔄) (fT: val) : val :=
  fn: ["b"] :=
    let: "bx" := Load Na1Ord (ty_mty (box_ty ty)) "b" in
    Newlft;;
    let: "p" := &ᵘ "bx" in              (* droppable borrow of the pointee, at κ' *)
    letcall: "u" := fT ["p"] in         (* T's drop, κ' live, ty's lifetimes dangling *)
    Endlft;;
    new_delete.delete [ #(ty_bsize ty); #(ty_align ty); "bx"];;
    let: "r" := MkTuple [] in return: ["r"].

Lemma drop_box_glue_fn_type {𝔄} (ty: type 𝔄) fT tr :
  syn_nocell 𝔄 → typed_val fT (drop_fn_ty ty) (fT, tr) →
  typed_val (drop_box_glue_fn ty fT) (drop_fn_ty (box_ty ty)) (drop_box_glue_fn ty fT, ()).
```

- Steps: the move-out as in §5.1; `tctx_own_to_oplace`; `type_newlft [ϝ]`;
  `type_borrow_droppable_place_instr` at `K := PHole` of the box (the pointee becomes
  `Blocked (uninit (syn_ulm 𝔄)) κ'`); `type_letcall` with `x := κ'` (premise
  `ϝ'' ⊑ₑ κ'`, from `L`); `type_endlft` with `unblock_tctx_oplace` (its premise
  `lctx_lft_alive (ty_lft (uninit _)) = static`); then `type_drop_oplace_instr` on
  `OfTy (uninit _)`.
- This is the typing counterpart of RFC 1327's requirement that the glue of `T` itself be
  dangling-safe. Rust checks it with dropck and `PhantomData<T>`. Here it is compositional:
  `drop_box_glue_fn` has the dangling type only if `fT` has (`drop_fn_ty ty`). With
  `fT : drop_fn_live_ty ty`, the inner call needs `ϝ'' ⊑ ty_lft ty`, so the composite only gets
  `drop_fn_live_ty (box_ty ty)` (variant lemma, same proof). There is no separate dropck
  analysis and no `PhantomData`.
- `Box<Box<&'a i32>>` is `drop_box_glue_fn (box_ty (&shr{α} int)) (drop_box_forget_fn _)`.

A `Vec`-like drop (a loop over the elements of a `Box<[T]>`) needs loops over slice elements
with droppable borrows of elements. That machinery is not present, so it is out of scope.

## 6. Staged implementation plan

| stage | content | files | difficulty |
|---|---|---|---|
| S1 | `fp_live` field, `FPg` constructor, `FP`/`FPlive` notations, `fp_E` with the `match`, `fn_params_dist`/`fp_E_ne`, `fp_E_live` | `function.v`; check `spawn.v`, `fn_ptr.v`, `drop_box.v` and the 8 examples using `FP` (34 sites, unchanged source if `FP` is a notation) | low: the existing proofs should go through after `simpl`. Rebuild: dependents of `function.v` only |
| S2 | `live` notations for `fn` / `fn↯` | `function.v` | low |
| S3 | `drop_spec`, `drop_fn_ty`, `drop_fn_live_ty`; `drop_box_forget_fn` and `drop_box_forget_fn_type` (§5.1) | `drop_box.v` | low–medium: a script like `drop_box_fn_type` plus `type_drop_oplace_instr` |
| S4 | caller example `drop_box_ref_after_type` (§5.1), and as a comment the failing implied-bounds variant | new `examples/dangle.v` | medium: a copy of `drop_box_i32_type` with `&shr{α}` |
| S5 | `drop_box_glue_fn` and its two typings (§5.2) | `drop_box.v` or `examples/dangle.v` | medium: `type_newlft`/`type_endlft` and `unblock_tctx_oplace` inside a callee |
| S6 | `fn_subtype_E`, `tctx_fn_weaken_E`, `drop_fn_ty_live` (dangling ⊑ live) | `function.v`, `drop_box.v` | low–medium: unfolding `tc_opaque` and `▷ □` in `fn`'s ownership |
| S7 | interface manifest: `fn_params` (decl), `fp_E`; "Drops": `drop_fn_ty`, `drop_fn_live_ty`, `drop_box_forget_fn_type`, `drop_box_glue_fn_type`, `fn_subtype_E`; `!assumptions` for the new examples; `make interface-axioms` | `tools/interface/manifest.txt` | low |

S1 and S2 are the whole feature; S3 to S7 are its demonstration and conveniences.

## 7. Open decisions

**D1. How a function type says which lifetimes dangle.**
- (a) **`fp_live: option (list lft)`**: list the *live* lifetimes; with `Some`, no implied
  bounds (§3.1). The callee's `E` is a concrete list, and the caller proves only `ϝ ⊑ κs` and
  `fp_E_ex`.
- (b) A boolean `fp_implied` plus explicit `fp_E_ex`: the same expressiveness, and the user
  writes `ϝ ⊑ₑ κ` by hand.
- (c) A list of *dangling* lifetimes, filtered out of the implied bounds by lifetime equality.
  This is sound but not usable; see F3.
- (d) Filtering by atoms (`lft = gset nat`, `lifetime_full.v:88`). This removes too much:
  local lifetimes share their parents' atoms (`llctx_elt_new`, `lft_contexts.v:72`:
  `κ = ⊓κl ⊓ Λ`), so a dangling `α ⊑ₗ [ϝc]` would also remove `ϝ ⊑ κ` for every
  `κ ⊑ₗ [ϝc]`.
- (e) A per-argument "dangling" flag. This is too coarse:
  `&uniq_droppable{κ} (box_ty (&shr{α} int))` needs `κ` live and `α` dangling in the same
  argument.
- (f) A type former `dangle ty` with `ty_lfts := []`. This is not provable; see F4.

**Recommendation: (a).** It matches "some lifetime arguments may dangle": you name the ones
that may not.

**D2. With a live list, keep the `ty_E` well-formedness facts among live lifetimes?**
- (a) No: drop all of `tyl_E`/`ty_E`, and the user adds needed facts to `fp_E_ex`.
- (b) Keep the elements whose lifetimes are all in `κs`. This needs a membership test on
  abstract lifetimes, which is the same problem as D1 (c).

**Recommendation: (a).** None of the drop functions needs such a fact.

**D3. Result type with a live list:** no `ϝ ⊑ ty_lft oty` and no `ty_E oty`.
**Recommendation: yes**, the same as for the arguments. These are callee assumptions, and the
callee only has to *produce* a value of `oty`.

**D4. Function subtyping.**
- (a) `fn_subtype_E` and `tctx_fn_weaken_E` only (S6).
- (b) Also covariance of `fn_ptr_ty` in its function type.
- (c) None.

**Recommendation: (a).** (b) only when a function pointer of a dangling drop has to be stored
at a non-dangling type.

**D5. Drop-function vocabulary.**
- (a) `drop_fn_ty` (dangling) and `drop_fn_live_ty` as in §4, with `drop_box_fn_ty`
  unchanged.
- (b) Also restate `drop_box_fn_ty lm := drop_fn_ty (box_ty (uninit lm))`.
- (c) Only the general `live` notation, no drop vocabulary.

**Recommendation: (a)**, with the user's choice of the names.

**D6. `ty_E` of `uniq_drop_ty` (`uniq_drop.v:66`) contains `ty_outlives_E ty κ`.** With
implied bounds, this makes a droppable borrow of a value with a dead lifetime unusable as an
argument. The ownership does not need it.
- (a) Leave it: the live list covers the dangling case.
- (b) Make `ty_E` of `uniq_drop_ty` just `ty_E ty`: implied-bounds drop functions then accept
  dangling contents, but lose `κ ⊑ ty_lft ty` (no current proof uses it).

**Recommendation: (a)**, so that nothing existing changes.

**D7. Names:** `fp_live` / `FPlive` / the keyword `live` (recommended), or `fp_dangle` with the
opposite reading of the list.

**D8. Examples in scope:** §5.1 (callee and caller, with the negative variant as a comment) and
§5.2. **Recommendation:** both. The `Vec`-like loop is out of scope.

## 8. Soundness and provability flags

- **F1 (sound by construction).** The core change is sound without new semantic work.
  - The ownership of `fn` checks the body for every `y` and `ϝ`, under whatever context
    `fp_E (fp y) ϝ` is (`function.v:111-122`).
  - `type_call_iris'` only transports `fp_E` from the caller's premise (`ToEfp`,
    `function.v:251`).
  - A smaller `fp_E` gives the callee fewer assumptions and asks the caller to prove less, so
    no existing proof is affected beyond the new field.
- **F2 ("the callee cannot observe α's data" is not a new theorem).** It follows from each
  memory-accessing rule's own soundness:
  - Each rule that reads through a lifetime has a liveness or inclusion premise (§1.3), which
    a callee cannot discharge for `α` without a fact in `fp_E`.
  - A rule without such a premise is, by its own proof, sound at a dead lifetime.
  - So there is no Rust-style `unsafe` obligation (RFC 1327's eyepatch is `unsafe` because
    rustc does not check the impl body; here the body is type-checked).
- **F3 (design (c) of D1 is not usable).**
  - The body must be typed uniformly for all `y`, including instantiations where a live
    parameter equals a dangling one (`κ = α`). A filter by equality removes `ϝ ⊑ κ` there too,
    so a uniform callee proof cannot use `κ` alive.
  - With abstract `κ α`, `bool_decide (κ = α)` does not reduce, so `fp_E (fp y) ϝ` is a stuck
    term in the callee and `solve_typing` fails on it.
- **F4 (a `dangle ty` type former with `ty_lfts := []` is not provable).**
  - `ty_share` (`type.v:653`) and `ty_shr_guard_proph` would receive only
    `κ ⊑ lft_intersect_list [] = static`, and must still share the contents and guard their
    prophecy.
  - For `ty := &uniq{α} T`, the referent lives in a borrow at `α`. With `α` dead it cannot be
    opened, so neither law can be proved.
  - `default_shr` does not help, for the same reason as in droppable-borrows.md §10 (D4
    changed).
- **F5 (constraint, not unsoundness).** A dangling drop must take `&uniq_droppable`, not
  `&uniq` (§1.4): `&uniq{κ} (… α …)` carries `κ ⊑ ty_lft` in its ownership and cannot be formed
  for a dead `α`.
- **F6 (leaks).** `drop_box_forget_fn` forgets the pointee's ownership. For a `ty` that owns
  boxes this leaks them, which is sound but is Rust's glue only for types without drop glue.
  `drop_box_glue_fn` is the general form.
- **F7 (no hidden liveness at the call).** The call's other premise,
  `Forall (lctx_lft_alive E L) L.*1.*1`, concerns only lifetimes still in the caller's `L`. A
  dead `α` has been removed from `L` by `type_endlft` (`programs.v:274`). If `α` is still in
  `L` and is passed as dangling, that is also fine: it is merely not assumed.

No statement in this document is believed to be unsound. The only "not provable" items are
the rejected alternatives F3 (unusable) and F4 (unprovable).

## 9. Implementation (branch `dangle`) and deviations

Decisions D1–D8 were implemented as recommended. Stages S1–S7 are one commit each.

- **S1** (`function.v`): `fn_params` with the constructor `FPg` and the field `fp_live`, `FP` and
  `FPlive` notations, `fp_E` with the `match`, `fn_params_dist`, `fp_E_ne`, `fp_E_live`. No
  existing proof or use of `FP` changed. The last notation parameter is named `st`, because
  `at` is a keyword. Build: clean full build at `-j8`, 39:55 wall time (5756 s user).
- **S2** (`function.v`): `fn<p>(live κs; E; ity, ..) → oty`, `fn<p>(live κs; E) → oty` and
  `fn↯<p>(live κs; E; ity, ..) → oty`. As in the other `fn` notations, the arguments are
  separated by `,` and a tuple parameter is written `(κ, α)`. Build: 1:41.
- **S3** (`drop_box.v`): `drop_spec`, `drop_fn_ty`, `drop_fn_live_ty`, `drop_box_forget_fn`,
  `drop_box_forget_fn_type`. Deviations:
  - `drop_box_forget_fn_type` has no premise `lty_freeb (OfTy ty) = true`. It follows from
    `Sized 𝔄` (`syn_vsized_sized'`).
  - The program has `#☠` in place of `drop_boxes (OfTy ty) "bx"` (its value), and the sizes as
    `#(Z.of_nat (ty_bsize ty))`, `#(Z.of_nat (ty_align ty))`.
  Build: 0:16.
- **S4** (`examples/dangle.v`): `drop_box_ref_after_type`. The program is a function of `α`
  (`drop_box_ref_after α`), because the value `drop_box_forget_fn (&shr{α} int)` is. The failing
  implied-bounds variant is a comment at the call. Build: 0:07.
- **S5** (`drop_box.v`): `drop_box_glue_fn`, `drop_box_glue_fn_type`,
  `drop_box_glue_fn_live_type`; in `examples/dangle.v`, `drop_box_box_ref_type` (the glue of
  `Box<Box<&'a i32>>`). Deviations:
  - Both typings need `Sized 𝔄` (the move out of the borrow, `tctx_own_to_oplace`, and the
    free at the static size).
  - The program binds `fT` (`let: "f" := fT in`), because `type_letcall` takes the function
    from the context, and it returns the result `"u"` of the inner call.
  - In `drop_box_glue_fn_live_type`, the inner call's premise is proved by hand
    (`ty_outlives_E_elctx_sat`): `solve_typing` does not split the abstract `ty_E ty`.
  - `drop_box.v` imports `place_forget_gen` (`syn_layout_ulm`, `syn_sized_ulm`).
  Build: 0:29.
- **S6** (`function.v`, `drop_box.v`): `fn_gho_weaken_E`, `fn_subtype_E`, `tctx_fn_weaken_E`,
  `drop_fn_ty_live`. Deviation: the second premise is
  `∀y ϝ, elctx_sat (fp_E (fp' y) ϝ) [] (fp_E (fp y) ϝ)` (equivalent to the entailment of §3.3,
  because `elctx_interp` is persistent; `solve_typing` can prove it). Build: 2:46.
- **S7**: manifest entries in "Functions" (`fn_params`, `fp_E`, `fn_subtype_E`,
  `tctx_fn_weaken_E`; removed from the signature list) and "Drops" (`drop_spec`, `drop_fn_ty`,
  `drop_fn_live_ty`, `drop_fn_ty_live`, `drop_box_forget_fn(_type)`, `drop_box_glue_fn(_type,
  _live_type)`), `!assumptions` for the five new typings and examples. `make interface-axioms`
  passes (44:12): the new typings use only `functional_extensionality_dep` and
  `Eqdep.Eq_rect_eq.eq_rect_eq`.

Remaining gaps: a `Vec`-like drop
loop (§5.2); `drop_box_fn_ty` keeps the implied bounds (D5 (a)); `uniq_drop_ty` keeps
`ty_outlives_E ty κ` in its `ty_E` (D6 (a)).

## 10. Covariance of `fn_ptr_ty` (D4 (b), branch `fnptr-covariant`)

`fn_ptr_ty fty` owns `l ↦ᶠ fx.1 ∗ □ fun_own fty fx`. The function heap fixes only the
closure `fx.1`, not the type, so the pointer type is covariant in `fty` for every map `f` of
function values that keeps the closure (`typing/fn_ptr.v`, "Covariance"):

```coq
Lemma fn_ptr_subtype {ℭ ℭ'} (fty: type (exec_funₛ ℭ)) (fty': type (exec_funₛ ℭ'))
    (f: exec_funₛ ℭ →ₛ exec_funₛ ℭ') E L :
  (∀x, (f ~~$ₛ x).1 = x.1) →
  subtype E L fty fty' f → subtype E L (fn_ptr_ty fty) (fn_ptr_ty fty') (at_thin_ptr_mapₛ f).
```

- `fn_ptr_eqtype` (both maps keep the closure), `fn_ptr_subtype_id`/`fn_ptr_eqtype_id` (at
  `idₛ`, so that the model is unchanged, e.g. with `fn_subtype_E`) and `tctx_fn_ptr_subtype`
  (for `p ◁ᵥ fn_ptr_ty fty` in a context, by `tctx_subtype_val`).
- The persistent `fun_own` of the pointer is converted under `□`: the ownership part of
  `type_incl` is itself persistent, so `□ own fty x` gives `□ own fty' (f x)`, although the
  ownership of `fty'` need not be persistent.
- The closure condition is needed: the points-to `l ↦ᶠ fx.1` names the closure. Every existing
  function subtyping (`fn_subtype_E`) is at `idₛ`.
- `drop_fn_ptr_live` (`typing/drop_box.v`): `fn_ptr_ty (drop_fn_ty ty) <: fn_ptr_ty
  (drop_fn_live_ty ty)`. Example: `drop_box_ref_ptr_type` (`typing/examples/dangle.v`) makes
  `&ᶠ drop_box_forget_fn (&shr{α} i32t)` and returns it at `fn_ptr_ty (drop_fn_live_ty _)`.
