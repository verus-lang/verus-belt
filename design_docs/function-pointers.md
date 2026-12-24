# Function pointers: a function heap, `FnAlloc` and the read `:=ᶠ` (design, 2026-11-15)

Design pass (doc only): branch `fnptr-design`, from `memory-model` at `06d6206` (after the merge
of `ptr-addr`, `design_docs/pointer-addresses.md`, stages 1–3). User request:

> Actual function-pointer types. A special "function heap" in the machine state that maps
> pointers to functions (represented similarly to `RecV`). The semantics has a rule to read
> from it (`:=ᶠ`), typed so that `f :=ᶠ *p` goes from `p ◁ᵥ fn_ptr_ty fty` to `f ◁ᶠ fty`.

Paths below are relative to `src/lambda_verus/`; MiniRust paths are relative to
`~/minirust/spec/`. Every line number was checked against `06d6206`.

## 0. Summary

- Today a function is only a closure `RecV f xl e` (`lang/lang.v:134-136`), a value of the
  expression language with no bytes. It is typed by `p ◁ᶠ fty` (`fun_own`,
  `typing/type_context.v:99-107`), never by `◁ᵥ`. It cannot be stored in memory, passed as a
  `◁ᵥ` argument, or compared. This is the deviation recorded in `design_docs/minirust-ops.md:77`
  ("`FnPointer(f)` … a function pointer cannot be stored in memory").
- **Recommended design:**
  - **State.** The machine state gets a third component, the **function heap**
    `st_fns : gmap block (Z * val)`. It maps the block of a function allocation to its address
    and its closure. Entries are never changed or removed.
  - **Creating entries.** A new instruction `FnAlloc e` (notation `&ᶠ e`) turns the closure `e`
    into a pointer. It is MiniRust's `allocate(AllocationKind::Function, 0, 1)`: a fresh block
    and a fresh valid address, which is neither inside a live data allocation nor equal to the
    address of another function. Data allocations (`AllocS`) also avoid the addresses of
    functions, as MiniRust's `overlaps` check requires.
  - **Reading entries.** A new instruction `FnLoad e` (notation `*ᶠ e`; the let form
    `let: f :=ᶠ *p in e`) reads the closure: `FnLoad #l` steps to `f` if
    `st_fns !! l.1 = Some (l.2, f)`, so the block and the address must both match, as in
    MiniRust's `fn_from_ptr`. Otherwise it is stuck (UB).
  - **Ghost state.** A ghost map with persistent fragments `l ↦ᶠ f`.
  - **The type.** `fn_ptr_ty fty : type (at_thin_ptrₛ (exec_funₛ ℭ))` is a plain type (persistent,
    `Copy`) whose ownership of `(l, fx)` is `l ↦ᶠ fx.1 ∗ □ fun_own fty fx`.
  - **Why `at_thin_ptrₛ`.** Reusing `at_thin_ptrₛ` gives `MPtr`, `syn_val = Some (VPtr l)`, exact
    pointer bytes in `pbrel`, `NoCell` and the null niche, with **no change to `syn_type`**.
- **Typing rules:**
  - `type_fn_alloc_instr`: from `p ◁ᶠ fty` to `v ◁ᵥ fn_ptr_ty fty`;
  - `type_fn_load_instr`: from `p ◁ᵥ fn_ptr_ty fty` to `f ◁ᶠ fty`;
  - calling through a pointer is `let: f :=ᶠ *p in letcall: …`, plus a derived rule;
  - a function pointer converts to `ptr_ty`, for comparisons and transmutes;
  - `type_fn_ptr_eq_instr` compares function pointers exactly.
- **Safe code is unchanged.** No existing typing rule changes its statement. The state change
  touches `lang/lang.v`, `lang/heap.v`, `lang/races.v`, `lang/lifting.v`, `lang/adequacy.v` and
  `typing/soundness.v`.
- **Estimate:**
  - stage 1 (language, heap, WP lemmas): about 400–500 changed lines, and a full rebuild;
  - stage 2 (the type and the rules): about 250 lines, in a new file;
  - stage 3 (examples, derived call rule, docs, interface): about 250 lines.

## 1. What exists today

### 1.1 Language

- `expr` has `Rec f xl e` and `App e el` (`lang/lang.v:65-91`). `App` evaluates the function
  first (`AppLCtx`, `lang/lang.v:170, 199`), then the arguments left to right (`AppRCtx`).
- `val := RecV f xl e {Closed} | MLitV (v : Value)` (`lang/lang.v:134-136`). A closure is a
  `val` but not a MiniRust `Value`. `Value` (`lang/minirust.v:252-258`) cannot contain one,
  since `Value : Set` is defined before `expr`, and `expr` contains `MLit (v : Value)`.
- `BetaS` (`lang/lang.v:440-444`) applies a closure. With a non-closure in function position,
  `App` is stuck (`stuck_term := App (MLit (VInt 0)) []`, `lang/lang.v:382`).
- The state is `state := gmap thin_ptr (lock_state * abyte) * bool` (`lang/lang.v:159-160`): the
  byte heap and the global lock. `σ_map` / `$σ` (`lang/lang.v:162-165`) maps the heap.
  `σ.1` / `σ.2` / `$σ` are used only in `lang/lang.v`, `lang/heap.v` and `lang/races.v`. The
  initial state `(∅, false)` appears in `lang/adequacy.v:35` and `typing/soundness.v:47, 52,
  99`.
- Allocation (`AllocS`, `lang/lang.v:445-450`; `AllocOomS`, `lang/lang.v:453-458`) requires
  `alloc_ok σ.1 n a l` (`lang/lang.v:325-327`). It has five conjuncts:
  - `l.1 ≠ no_provenance`;
  - the block is empty;
  - the address is aligned;
  - the range is valid (`ptr_valid_range`, `lang/minirust.v:214-216`);
  - the range is free (`addr_free`, `lang/lang.v:319-320`).

  `0 < n`, so there are no zero-sized data allocations. The block in `alloc_fresh_ok` is
  `fresh_block` (`lang/lang.v:798-801`, `820`); the decision procedure is `alloc_ok_dec`
  (`lang/lang.v:843`).
- Pointer comparisons are by address, deterministic and state-independent (`BinOpOrd`,
  `lang/lang.v:360-362`, `val_cmp`). The pointer without provenance is `addr_ptr a`, in the
  reserved block `no_provenance` (`lang/minirust.v:78-82`).

### 1.2 Heap and logic

- `heapGS` (`lang/heap.v:39-49`) holds the ghost names of the byte map, the freeable map and
  the read bank.
- `heap_ctx σ` (`lang/heap.v:190-194`) is the byte context, the freeable map, the pure
  `heap_freeable_rel σ hF` (`lang/heap.v:57-60`, which includes `addr_disjoint σ.1`,
  `lang/heap.v:53-54`) and the atomic-lock context.
- `heap_ctx_addr_ne` (`lang/heap.v:1061-1062`) says that two allocated bytes at the same
  address are at the same location.
- The state interpretation is `heap_ctx σ ∗ time_interp` (`lang/lifting.v:24`).
- `wp_alloc_bytes` (`lang/lifting.v:777-781`) uses Löb because of `AllocOomS`.
- Adequacy (`lang/adequacy.v:11-20, 33-60`) allocates the ghost state of the empty heap.

### 1.3 Types of functions

- The syntactic type of a function value is `exec_funₛ ℭ` (`prophecy/syn_type.v:31`). Its
  values are `val * ~~ℭ` (`prophecy/syn_type.v:115`): the closure and the "function value"
  `c` that the specification is indexed by.
- Its layout is `plain_meta MPtr` (`prophecy/syn_type.v:845`), but `syn_val` is `None`
  (`prophecy/syn_type.v:898`). So no bytes ever represent a closure (`ty_bytes` needs
  `ty_val x = Some _`). `pbrel` has the placeholder `∃ w, fbs_decode MPtr fbs w`
  (`prophecy/pbrel.v:79`; `design_docs/byte-prophecies.md:1004-1006`: "decodable fn-ptr
  bytes", a case that is vacuous today).
- `fn u fp spec : type (exec_funₛ ℭ)` (`typing/function.v:128-142`) is a plain type. Its
  ownership of `x` is:

      ∃ fb kb kub bl e H, ⌜x.1 = RecV fb (kb::kub::bl) e⌝ ∗ ▷ □ ∀ …, typed_body … (body) …

  It is persistent, `Send` (`typing/function.v:174`) and `Sync` (`:178`). It is also `Copy`
  through `simple_type_copy` (`typing/type.v`), since `syn_nocell (exec_funₛ _) = true`
  (`prophecy/syn_type.v:955-960`).
- `fun_own ty x tid v := ∃ d, ⌜v = x.1⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid`
  (`typing/type_context.v:99-101`); notation `p ◁ᶠ ty` (`:107`). `wp_fun` (`:124-131`)
  evaluates the path.
- `typed_val v ty a` (`typing/programs.v:82-84`) types a closure literal.
- The rules that introduce and consume functions:
  - `type_fnrec` and `type_fn` (`typing/function.v:466, 492`) introduce a function;
  - `type_call_iris'` (`:238`), `type_call` (`:352`), `type_call_unwind` (`:387`) and
    `type_letcall` (`:427`) consume `p ◁ᶠ fn …` at the head of a `call:` / `letcall:`
    (`lang/notation.v:118-129`).
  The only example is `typing/examples/function.v` (`call_get_snd_type`, `:160-182`).
- Related value types:
  - `ptr_ty : type thin_ptrₛ` (`typing/pptr.v:27-31`), a raw thin pointer;
  - `&shr{κ} ty : type (at_thin_ptrₛ 𝔄)` (`typing/shr_bor.v:72`);
  - `val_own` (`typing/value_ctx.v:37-39`) and `copy_val_tctx_incl`
    (`typing/value_ctx.v:409-411`).

## 2. MiniRust's model

- **Allocation at start.** The machine has `fn_ptrs: Map<FnName, ThinPointer>`
  (`lang/machine.md:43`). At start, every function of the program gets a zero-sized
  allocation: `mem.allocate(AllocationKind::Function, Size::ZERO, Align::ONE)`
  (`lang/machine.md:161-165`). These allocations are never freed: the leak check accepts
  `Function` (`mem/basic.md:284-291`; `AllocationKind`, `mem/interface.md:60-72`).
- **Addresses.** `allocate` picks the address demonically: `addr > 0`, aligned, `addr + size`
  in range, and not overlapping any live allocation (`mem/basic.md:92-142`). For a zero-sized
  allocation at `a`, `overlaps` (`mem/basic.md:71-84`) holds for a range `[a', a'+n)` iff
  `a' ≤ a < a'+n` (if `n > 0`), or `a = a'`. The comment there says: "the function pointer
  logic currently relies on this". So:
  - two functions have different addresses;
  - no live data byte is at a function's address.
- **Values.** `Constant::FnPointer(fn_name)` evaluates to `Value::Ptr(fn_ptrs[fn_name].widen(None))`
  (`lang/step/expressions.md:42-45`). Its type must be `Type::Ptr(PtrType::FnPtr)`, and the
  name must exist (`lang/well-formed.md:306-308`). `VTableMethodLookup` also produces function
  pointers (`lang/step/operators.md:153-163`).
- **The type.** `PtrType::FnPtr` (`mem/pointer.md:168`) is not a safe pointer
  (`safe_pointee` is `None`, `mem/pointer.md:178-182`), and its metadata is `None`
  (`:184-190`). `check_ptr` (`lang/representation.md:505-533`) only checks that the address
  is in range: **a MiniRust fn pointer may be null, dangling or without provenance as a
  value**. It is encoded like any thin pointer.
- **Calls.** `Terminator::Call` evaluates the callee value, then calls `fn_from_ptr`
  (`lang/step/terminators.md:263-288`). `fn_from_ptr` (`lang/machine.md:331-343`) requires
  metadata `None`, then searches `fn_ptrs` for a thin pointer **equal** to the value (address
  *and* provenance); otherwise it is UB. So a pointer without provenance, an offset fn
  pointer, or a data pointer at the same address is UB to call. The callee type must be
  `FnPtr` (`lang/well-formed.md:765`). The arguments are checked for ABI compatibility
  (`check_abi_compatibility`, `lang/step/terminators.md:66-133`). `Spawn` also takes a fn
  pointer (`lang/step/intrinsics.md:310-311`).
- **Comparisons.** Fn pointers are compared like other pointers, by address (`compare_ptr`;
  see `pointer-addresses.md` §1.4).

## 3. The design

### 3.1 The function heap in the state (D1, D2, D4)

    Record state := State {
      st_mem  : state';                 (* the byte heap (was σ.1) *)
      st_lock : bool;                   (* the global lock (was σ.2) *)
      st_fns  : gmap block (Z * val);   (* the function heap *)
    }.

- **Indexing.** An entry `st_fns !! b = Some (a, f)` is a function allocation with id `b` (its
  provenance) at address `a`, with closure `f`. Keying by block, as MiniRust's `AllocId`, makes
  "the block is a function block" a lookup.
- **Contents.** The entries are always closures (`f = RecV …`); `FnAllocS` only accepts closures
  (§3.3).
- **Initial state.** `State ∅ false ∅`.
- **Updating the byte heap.** `σ_map f σ` becomes `{| st_mem := f σ.(st_mem); st_lock :=
  σ.(st_lock); st_fns := σ.(st_fns) |}`; `$σ` stays.
- **Renaming.** The 55 occurrences of `σ.1` / `σ.2` (29 in `lang/lang.v`, 14 in `lang/heap.v`,
  12 in `lang/races.v`) become `σ.(st_mem)` / `σ.(st_lock)`. Local notations `σ.ₘ` / `σ.ₗ`
  would shorten them.

**Well-formedness invariant.** It is pure, kept in `heap_ctx`. The disjointness part is MiniRust's
`overlaps`, restricted to the live allocations:

    Definition fns_ok (σ : state) : Prop :=
      ∀ b a f, σ.(st_fns) !! b = Some (a, f) →
        b ≠ no_provenance ∧ ptr_valid (b, a) ∧
        (∀ i, σ.(st_mem) !! (b, i) = None) ∧                (* no bytes in a function block *)
        (∀ b' i, is_Some (σ.(st_mem) !! (b', i)) → i ≠ a) ∧  (* not inside a data allocation *)
        (∀ b' a' f', σ.(st_fns) !! b' = Some (a', f') → a = a' → b = b').  (* distinct *)

### 3.2 Expressions (D7, D8)

    | FnAlloc (e : expr)      (* &ᶠ e : the pointer to a new function allocation of the closure e *)
    | FnLoad (e : expr)       (* *ᶠ e : the closure of the function pointer e *)

- **Evaluation contexts.** `FnAllocCtx`, `FnLoadCtx`.
- **Boilerplate.** `is_closed`, `subst`, `fill_item`, `expr_beq` and the `Closed` instances get
  one case each.
- **Notations** (`lang/notation.v`):
  - `&ᶠ e`;
  - `*ᶠ e`;
  - `let: f :=ᶠ *p in e` := `let: f := FnLoad p in e` (the user's `f :=ᶠ *p`);
  - `callptr: p args → k` := `let: "_f" :=ᶠ *p in call: "_f" args → k`, and its `letcall` form.

### 3.3 Operational rules

    (** The address [a] is available for a function allocation. *)
    Definition fn_addr_ok (σ : state) (a : Z) : Prop :=
      ptr_valid (no_provenance, a) ∧                                  (* 0 < a < 2^ptr bits *)
      (∀ b i, is_Some (σ.(st_mem) !! (b, i)) → i ≠ a) ∧
      (∀ b a' f, σ.(st_fns) !! b = Some (a', f) → a' ≠ a).

    (** A block not used by the byte heap, the function heap, or [no_provenance]. *)
    Definition block_unused (σ : state) (b : block) : Prop :=
      b ≠ no_provenance ∧ (∀ i, σ.(st_mem) !! (b, i) = None) ∧ σ.(st_fns) !! b = None.

    | FnAllocS f xl e b a σ :
        Closed (f :b: xl +b+ []) e → block_unused σ b → fn_addr_ok σ a →
        head_step (FnAlloc (Rec f xl e)) σ []
          (MLit (VPtr (b, a))) (σ with st_fns := <[b := (a, RecV f xl e)]> σ.(st_fns)) []
    | FnAllocOomS f xl e σ :
        Closed (f :b: xl +b+ []) e → (¬ ∃ a, fn_addr_ok σ a) →
        head_step (FnAlloc (Rec f xl e)) σ [] (FnAlloc (Rec f xl e)) σ []
    | FnLoadS l f σ :
        σ.(st_fns) !! l.1 = Some (l.2, f) →
        head_step (FnLoad (MLit (VPtr l))) σ [] (of_val f) σ []

- **`FnAlloc` creates a new allocation.**
  - Its argument is a closure *expression* `Rec f xl e` (closed). This is how `BetaS` matches
    closures (`lang/lang.v:440-444`).
  - The block is any unused block (`fresh_block`, extended to `dom st_fns`, gives one).
  - The address is any valid address that is in no live data allocation and differs from the
    address of every function. This is MiniRust's address choice for a zero-sized allocation.
  - The address is not aligned to anything: `Align::ONE`.
- **Out of memory.** `FnAllocOomS` is MiniRust's "no behaviour" when there is no address, as
  `AllocOomS`. Without it, the soundness theorem (`not stuck`) would need an address to always
  exist, which is false in a finite address space.
- **`FnLoad` reads an entry.** It requires the **exact thin pointer**: the block (provenance) and
  the address. So these are all stuck, as in MiniRust's `fn_from_ptr`:
  - `FnLoad (addr_ptr a)` (no provenance);
  - an offset function pointer;
  - a data pointer at the same address;
  - a wide pointer (a `VTuple`, so no `VPtr`).

  The function heap is immutable, so `FnLoad` is a single atomic step without race detection.
- **`AllocS` avoids function blocks and addresses.** `alloc_ok` takes the full state, and gets
  two more conjuncts: `σ.(st_fns) !! l.1 = None`, and
  `∀ b a f, σ.(st_fns) !! b = Some (a, f) → ¬ (l.2 ≤ a < l.2 + n)`.
  Together with `fn_addr_ok`, this gives MiniRust's `overlaps` in both directions.
- **Accesses through a function pointer are UB.** A function block has no bytes, so every access
  of non-zero size through a function pointer is stuck:
  - `Load` and `Store`: the `mem_range` check fails;
  - `Free`: `FreeS` needs `0 < n` and the bytes;
  - `OffsetInbOp` by `z ≠ 0`: `signed_deref (thin_ptr_alive σ)` fails.

  This matches MiniRust: the allocation has size 0. Accesses of size 0 succeed, as everywhere.
- **No ABI check.** `BetaS` substitutes untyped values. An arity mismatch is stuck
  (`subst_l = None`); a type mismatch is not detected operationally (deviation: only typed calls
  are supported). See §3.10.

### 3.4 Ghost state and heap lemmas (D5)

- `heapGS` gets `heap_fns_inG :: ghost_mapG Σ block (Z * val)` and `heap_fns_name`.
- `heap_ctx σ` gets `ghost_map_auth heap_fns_name 1 σ.(st_fns) ∗ ⌜fns_ok σ⌝`.

      Definition fn_mapsto (l : thin_ptr) (f : val) : iProp Σ := l.1 ↪[heap_fns_name]□ (l.2, f).
      Notation "l ↦ᶠ f" := (fn_mapsto l f).

- `l ↦ᶠ f` is persistent and timeless (the ghost map's discarded fraction).
- New lemmas in `lang/heap.v`:
  - `heap_fn_alloc`: `block_unused σ b → fn_addr_ok σ a → heap_ctx σ ==∗ heap_ctx σ' ∗ (b, a) ↦ᶠ f`;
  - `heap_fn_lookup`: `heap_ctx σ -∗ l ↦ᶠ f -∗ ⌜σ.(st_fns) !! l.1 = Some (l.2, f)⌝`;
  - `heap_fn_addr_ne`: `heap_ctx σ -∗ l1 ↦ᶠ f1 -∗ l2 ↦ᶠ f2 -∗ ⌜l1.2 = l2.2 → l1 = l2 ∧ f1 = f2⌝`;
  - `heap_fn_data_ne`: `heap_ctx σ -∗ l1 ↦ᶠ f -∗ l2 ↦b [b] -∗ ⌜l1.2 ≠ l2.2⌝`;
  - `heap_fn_valid`: `heap_ctx σ -∗ l ↦ᶠ f -∗ ⌜ptr_valid l⌝`.
- Existing lemmas that change:
  - `heap_alloc_bytes` (`lang/heap.v:1038-1057`) and `heap_free_bytes` must preserve `fns_ok`.
    A data allocation avoids the function addresses (the new `alloc_ok` conjuncts). A free only
    removes bytes.
  - The ghost map of functions is untouched by byte operations.
- In `lang/adequacy.v`:
  - `lrustGpreS` and `lrustΣ` get `ghost_mapG Σ block (Z * val)` / `ghost_mapΣ`;
  - the proof allocates an empty map;
  - `fns_ok` holds for the empty state.

### 3.5 WP lemmas (`lang/lifting.v`)

    Lemma wp_fn_alloc E f xl e `{!Closed (f :b: xl +b+ []) e} :
      {{{ True }}} FnAlloc (Rec f xl e) @ E
      {{{ l, RET MLitV (VPtr l); ⌜ptr_valid l⌝ ∗ l ↦ᶠ RecV f xl e }}}.
      (* Löb, as wp_alloc_bytes, for FnAllocOomS *)

    Lemma wp_fn_load E l f :
      {{{ l ↦ᶠ f }}} FnLoad (MLit (VPtr l)) @ E {{{ RET f; True }}}.
      (* wp_lift_atomic_base_step_no_fork; heap_fn_lookup gives the step *)

- The lemma for comparing two function pointers needs nothing new: `pure_ptr_eq` compares by
  address.
- The *typed* comparison uses `heap_fn_addr_ne`. It follows the pattern of `wp_eq_thin_ptr`
  (`lang/lifting.v:622-626`):

      Lemma wp_fn_eq_thin_ptr E l1 l2 f1 f2 Φ :
        l1 ↦ᶠ f1 -∗ l2 ↦ᶠ f2 -∗ ▷ Φ (MLitV (VBool (bool_decide (l1 = l2)))) -∗
        WP BinOp EqOp #l1 #l2 @ E {{ Φ }}.

- `lang/proofmode.v` gets `wp_fn_load` / `wp_fn_alloc` tactics only if the examples need
  them; the lemmas are enough.

### 3.6 The value and its bytes (D6)

- **The type.** `fn_ptr_ty fty : type (at_thin_ptrₛ (exec_funₛ ℭ))`, for any
  `fty : type (exec_funₛ ℭ)`. Its value is `x = (l, fx)`, with `fx = (closure, c)`.
- **What reusing `at_thin_ptrₛ` gives, with no change to `prophecy/`:**
  - `syn_meta (at_thin_ptrₛ (exec_funₛ ℭ)) = plain_meta (ptr_mty (syn_kind (exec_funₛ ℭ)))`
    (`prophecy/syn_type.v:846`). This is `MPtr`, since `syn_kind (exec_funₛ _) = MKThin`
    (`prophecy/syn_type.v:734-739`).
  - `syn_val (l, fx) = ptr_val l PMThin` (`prophecy/syn_type.v:896`, `791-795`), which is
    `Some (VPtr l)` iff `ptr_valid l`. The function heap gives `ptr_valid` (`heap_fn_valid`).
    `syn_fval` is `fv_lift <$> syn_val` (`prophecy/syn_type.v:930`).
  - **Encode / decode.** These are those of `MPtr`: `PTR_SIZE` little-endian bytes of the
    address, with positioned provenance fragments `(b, i)` of the function block
    (`encode_ptr`, `pointer-addresses.md` stage 3). A round trip through memory gives back
    `VPtr (b, a)`, with its provenance. Permuted bytes, or an integer transmuted to a
    pointer, decode to `addr_ptr a`. `FnLoad` of that pointer is stuck, as in MiniRust.
  - **`pbrel`** is that of `at_thin_ptrₛ` (`prophecy/pbrel.v:80`): the bytes are exactly
    `encode_value MPtr (VPtr l)`, since the location is part of the value. So a
    `&mut fn(..)` pins the bytes of the pointer exactly. The placeholder for `exec_funₛ`
    (`prophecy/pbrel.v:79`, "decodable fn-ptr bytes", `byte-prophecies.md:1004`) stays
    vacuous (closures still have no bytes). It is not needed for function pointers; see D10
    for an optional cleanup.
  - **Possible bytes** are `PBPtr` (`lang/minirust.v:652`: reads of `usize` in `[1, 2^…)`). So
    `Option<fn(..)>` gets the null niche (`null_niche_layout`) like `Option<&T>`.
    (Deviation: MiniRust's `FnPtr` values may be null (`check_ptr` only checks the range); we
    use `MPtr`, which is non-null. This is Rust's own validity invariant for `fn` pointers, and
    the existing limitation of `MPtr` for raw pointers, `pointer-addresses.md`.)
  - `syn_nocell = true` (`prophecy/syn_type.v:955-960`).
- **Ownership.**

      Program Definition fn_ptr_ty {ℭ} (fty: type (exec_funₛ ℭ)) : type (at_thin_ptrₛ (exec_funₛ ℭ)) :=
        {| pt_gho x tid := (x.1 ↦ᶠ x.2.1 ∗ □ fun_own fty x.2 tid x.2.1)%I |}.

  It is a `plain_type` (`typing/type.v:955-960`):
  - persistent, because of the `□`;
  - `pt_const` and `pt_non_prophetic` hold, since `vπ` / `ξl` of `exec_funₛ` are constant /
    empty (`prophecy/syn_type.v:487, 556`).

  With `fty := fn u fp spec`, the `□` adds nothing, since `fn`'s ownership is persistent.
- **Instances:**
  - `Copy` (`simple_type_copy`: `NoCell`, persistent, default sharing);
  - `Send` if `Send fty` (`fn` is `Send`); `Sync` by `sync_default`;
  - `resolve` is `True`;
  - `NonExpansive fn_ptr_ty`.

  `fn_ptr_ty (fn …)` is therefore usable everywhere a `Copy` value type is:
  - function arguments and results (`◁ᵥ`);
  - boxes (`own_ty`), structs, enums (`Option<fn()>`);
  - union fields: a union owns its `Some` entries at their types (`typing/union.v:1-9`), so
    the `↦ᶠ` travels with the entry;
  - shared and unique borrows.

### 3.7 The typing rules (`typing/fn_ptr.v`, new)

    (** [&ᶠ p]: a function becomes a pointer to a new function allocation. The function stays
        (its ownership is persistent). The location is chosen by the machine (demonic). *)
    Lemma type_fn_alloc_instr {ℭ} (fty: type (exec_funₛ ℭ)) p E L I :
      (∀ x d tid, Persistent (fty.(ty_gho_own) x d d tid)) →
      typed_instr E L I +[p ◁ᶠ fty] (FnAlloc p)
        (λ v, +[v ◁ᵥ fn_ptr_ty fty; p ◁ᶠ fty])
        (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).

    (** [f :=ᶠ *p]: the closure of a function pointer, with the function type of the pointer.
        The pointer stays (it is Copy). *)
    Lemma type_fn_load_instr {ℭ} (fty: type (exec_funₛ ℭ)) p E L I :
      typed_instr E L I +[p ◁ᵥ fn_ptr_ty fty] (FnLoad p)
        (λ f, +[f ◁ᶠ fty; p ◁ᵥ fn_ptr_ty fty])
        (λ post '-[x], post -[x.2; x]).

- **Proof of `type_fn_load_instr`.**
  - `val_own` of `fn_ptr_ty` gives `v = MLitV (VPtr x.1)`; the fval is plain (`NoCell`), so
    `val_cells` is trivial. It also gives `x.1 ↦ᶠ x.2.1` and `□ fun_own fty x.2 tid x.2.1`.
  - `wp_fn_load` returns `x.2.1`, and `fun_own` is exactly `x.2.1 ◁ᶠ fty` at the value
    `x.2` (`tctx_fun_val`, `typing/type_context.v:116-117`).
- **The `FnAlloc` rule needs a closure expression.** `FnAllocS` matches `FnAlloc (Rec …)`, and
  `wp_fun` (`typing/type_context.v:124-131`) evaluates the path to the closure `x.1 = RecV fb …`
  (`fn`'s ownership, `typing/function.v:131-133`). The rule therefore needs `fty`'s ownership to
  say that `x.1` is a closure.
  - Fix (recommended): state the rule for `fty := fn u fp spec` (`type_fn_alloc_instr`).
  - Alternative: keep `fty` generic, with the premise `∀ x d tid, ty_gho_own fty x d d tid -∗
    ⌜∃ f xl e H, x.1 = @RecV f xl e H⌝`.

  In both cases the persistence premise is discharged by `fn`'s instance.
- **Typed literal.** `type_fn_alloc_val` is the variant for a closure literal `&ᶠ (fn: …)`, from
  `typed_val` (`typing/programs.v:82-84`). It is useful for `main`.
- **Forgetting the function.** `tctx_fn_ptr_to_ptr`: `tctx_incl E L (p ◁ᵥ fn_ptr_ty fty +:: T)
  (p ◁ᵥ ptr_ty +:: T) (λ post '(x -:: xl), post (x.1 -:: xl))`. The fvals agree:
  `ptr_val l PMThin` vs `if decide (ptr_valid l) then Some (VPtr l)`. The ownership of `ptr_ty`
  is `True`. With it, every raw-pointer rule applies to function pointers:
  - `type_ptr_eq_instr` / `ne` / `lt` … (`typing/minirust_ops.v:487-501`), with the
    comparison of the addresses;
  - `type_transmute_ptr_int_instr` (`:1155-1167`): `f as usize`;
  - `type_transmute_instr` (`:1048-1054`), to any type whose ownership is trivial.
- **Typed equality.** It uses `wp_fn_eq_thin_ptr`:

      Lemma type_fn_ptr_eq_instr {ℭ} (fty: type (exec_funₛ ℭ)) p1 p2 E L I :
        typed_instr E L I +[p1 ◁ᵥ fn_ptr_ty fty; p2 ◁ᵥ fn_ptr_ty fty] (p1 = p2)
          (λ v, +[v ◁ᵥ bool_ty]) (λ post '-[x1; x2], post -[bool_decide (x1.1 = x2.1)]).

  It says that function pointers are equal iff they are the same allocation. Since the closure
  is part of the entry, equal pointers have the same closure (`heap_fn_addr_ne`). Two
  `FnAlloc`s of the same closure give **different** pointers (§3.9, D1).
- **No transmute to `fn_ptr_ty`.** No rule transmutes *to* `fn_ptr_ty` (its ownership is not
  trivial, so `type_transmute_instr` does not apply). This is like `&shr`: a function pointer
  only comes from `&ᶠ`. An unsafe cast `*const () → fn()` is an Iris-level proof that uses a
  `↦ᶠ` obtained earlier.

### 3.8 Calling through a pointer

- `callptr: p args → k` is `let: "_f" :=ᶠ *p in call: "_f" args → k`. Its typing is
  `type_let` (`typing/programs.v:191-200`) with `type_fn_load_instr`, then `type_call`
  (`typing/function.v:352`) on `"_f" ◁ᶠ fn false fp spec`.
- Derived rule (`typing/fn_ptr.v`): `type_letcall_ptr`. It is `type_letcall` (`:427`) with a
  `p ◁ᵥ fn_ptr_ty (fn false fp spec)` element (consumed, or kept by `copy_val_tctx_incl`)
  instead of `p ◁ᶠ fn …`. The specification of the call uses `x.2.2`, the function value `c`
  of the pointee.
- **Steps.** `FnLoad` is one step and a `let` is one more. The number of steps does not matter
  for the typing rules (user rule: Skip / program steps never matter).
- **Unchanged.** Calls of closures (`type_call` on `◁ᶠ`) are unchanged. Direct calls of known
  functions keep using closures; only indirect calls go through the function heap. This is the
  Rust split: fn items are zero-sized and called statically; `fn` pointers are values.

### 3.9 Interactions

- **Comparisons.** These are by address (`BinOpOrd`, `val_cmp`), deterministic and
  state-independent, as for every pointer (`pointer-addresses.md` §4). Because of `fns_ok`:
  - function pointers never equal data pointers to allocated bytes (`heap_fn_data_ne`);
  - two function pointers are equal iff they are the same allocation (`heap_fn_addr_ne`).

  Rust does not guarantee either uniqueness or distinctness of function addresses. MiniRust
  does, with one address per function (`fn_ptrs`). With D1 (a), each `&ᶠ` gives a fresh
  address, so `&ᶠ f == &ᶠ f` is `false`. A MiniRust translation that wants one address per
  function allocates each function's pointer once (D1, §3.10).
- **Transmutes.**
  - Function pointer → integer: the address (`type_transmute_ptr_int_instr`, via
    `tctx_fn_ptr_to_ptr`).
  - Integer → pointer: a pointer without provenance (`type_transmute_int_ptr_instr`), which
    cannot be `FnLoad`ed (stuck; no `↦ᶠ`), as in MiniRust (`fn_from_ptr` compares provenance).
  - Function pointer → raw pointer (`f as *const ()`): the same value, by
    `tctx_fn_ptr_to_ptr`.
- **Unions.** A union field of type `fn_ptr_ty fty` is a `Some` entry owned at its type
  (`typing/union.v`). Writing the field and reading it back keeps the `↦ᶠ`. Reading another
  field's bytes *as* a function pointer gives no `Some` entry for it, as for `&shr`.
- **Byte prophecies.** `pbrel` at `at_thin_ptrₛ` pins the exact pointer bytes (§3.6). The gaps G1/G2
  of `byte-prophecies.md` (`:955-975`) concern `exec_funₛ` bytes, which never exist. Function
  pointers inside a borrowed enum or union are ordinary plain bytes (`pbrel_nocell_plain`
  applies, since `at_thin_ptrₛ` is `syn_nocell`).
- **Threads.** The function heap is global and immutable, so a `↦ᶠ` is valid in every thread.
  `fn_ptr_ty (fn …)` is `Send` and `Sync`. `typing/spawn.v` keeps taking closures; MiniRust's
  `Spawn` with a function pointer would be `spawn (*ᶠ p)`.
- **Races.** `FnLoad` and `FnAlloc` touch no bytes. `lang/races.v` (`next_access_head`) needs
  no new case, only the renaming of `σ.1`.

### 3.10 Deviations from MiniRust (to record in `minirust-ops.md`)

- **Allocation time.** Function allocations are made by an instruction (`&ᶠ`), not at machine
  start for each `FnName`. With D1 (a), `Constant::FnPointer(name)` translates to the pointer
  allocated by `&ᶠ` of `name`'s closure; the translation does that once, at the start of
  `main`, and passes the pointers down.
- **Capturing pointers.** A function body cannot *capture* a function pointer, only receive it
  as an argument. `type_fn` (`typing/function.v:492`) types closed bodies whose context is the
  arguments, and `typed_val` is a Coq `Prop`, which cannot depend on an Iris `↦ᶠ`. So mutual
  recursion through `Constant::FnPointer` needs D1 (b).
- **Null.** Function pointers are non-null (`MPtr`); MiniRust's `FnPtr` values may be null.
- **ABI.** No ABI-compatibility check at calls (closures are untyped); typed calls only.
- **Constant table.** `Constant::FnPointer`'s row in `minirust-ops.md:77` becomes
  "implemented (as `&ᶠ`)" with these notes.

## 4. Decisions (options and recommendations)

**D1. How entries are created.**
- (a) *Recommended.* A dynamic instruction `FnAlloc` (`&ᶠ e`), a zero-sized function
  allocation at a fresh address. It is simple, local to the language, and the initial state
  stays empty. Typing is one rule.
- (b) A static global function table: the initial state contains `st_fns` built from a program
  table `gmap block (Z * val)`, and `Constant::FnPointer(name)` is a literal `MLit (VPtr l_name)`.
  It is closer to MiniRust (one address per function, mutual recursion through pointers). But:
  - adequacy and `type_soundness` take the table as a parameter;
  - the typing judgments need a global context of persistent `l_g ↦ᶠ g` facts (an Iris
    assumption threaded through `typed_body` / `typed_val`);
  - the table must be proved typed by Löb over all its entries.

  About 300+ more lines, touching `typing/programs.v` and `typing/soundness.v`.
- (c) Both, with (b) later as a separate stage on top of (a); the heap, `FnLoad` and
  `fn_ptr_ty` are shared.

  *Recommendation:* (a) now, (b) as optional stage 4.

**D2. Representation of an entry.**
- (a) *Recommended.* `val`, restricted to closures by `FnAllocS` (which matches `Rec f xl e`).
  `FnLoad` returns `of_val f`, and `fun_own` / `◁ᶠ` (which are about `val`) apply directly.
- (b) A dedicated record `FnEntry f xl e {Closed}` with a coercion to `val`. It is "similar to
  `RecV`" literally, but duplicates `RecV`.

**D3. Addresses and disjointness.**
- (a) *Recommended.* As MiniRust's `overlaps` (§3.1, §3.3):
  - function addresses are valid;
  - they are distinct from each other;
  - they are not inside a live data allocation;
  - data allocations avoid them.

  Cost: `alloc_ok` takes the state and gets two conjuncts; `alloc_ok_dec` and `fns_ok`
  preservation. About 80 lines.
- (b) A fresh block only, with no address constraint. This is sound but imprecise: a function
  pointer may compare equal to a data pointer or to another function pointer; no
  `heap_fn_addr_ne`.

**D4. Shape of the state.**
- (a) *Recommended.* A record `{| st_mem; st_lock; st_fns |}`. All 55 projections are renamed
  once; adding further global components later (globals, vtables) is free.
- (b) Nested pairs `(state' * gmap …) * bool`, so that `σ.2` is unchanged and `σ.1` becomes
  `σ.1.1`. Smaller diff, worse to read.

**D5. Ghost state.**
- (a) *Recommended.* `ghost_map block (Z * val)` with discarded fragments: standard, gives
  persistent `↦ᶠ` and the lookup lemma.
- (b) `auth (gmap block (agree …))`: the same, by hand.

**D6. The syntactic type of `fn_ptr_ty`.**
- (a) *Recommended.* `at_thin_ptrₛ (exec_funₛ ℭ)`: no change in `prophecy/`. It gets `MPtr`,
  `syn_val`, `pbrel`, the niche and `NoCell` for free, and the value contains the location, the
  closure and the function value.
- (b) A new syntactic type `fn_ptrₛ ℭ`: a clearer name, but a case in every fixpoint of
  `prophecy/syn_type.v` (about 15) and `prophecy/pbrel.v`, `lang/fvalue.v` lemmas, and every
  `destruct 𝔄` proof. About 200+ lines more.
- (c) `thin_ptrₛ` with the function type in the ownership only. It loses the function value `c` from
  the refinement, so the caller's specification cannot mention it.

**D7. The read.**
- (a) *Recommended* (the user's request). A new expression `FnLoad e`, typed
  `p ◁ᵥ fn_ptr_ty fty → f ◁ᶠ fty`.
- (b) Make `App` accept a pointer in function position (`App #l el → App f el`), as MiniRust's
  `Call` takes a pointer. There is no read instruction, but `type_call` would need a second form
  and `stuck_term` a care.

**D8. Turning a function into a pointer.**
- (a) *Recommended.* `type_fn_alloc_instr` stated for `fn u fp spec` (§3.7).
- (b) Generic in `fty`, with a premise that the ownership implies a closure value.

**D9. Typed function-pointer equality.**
- (a) *Recommended.* `type_fn_ptr_eq_instr` (exact: the same allocation), plus the generic
  coercion to `ptr_ty`.
- (b) Only the coercion: the result is about addresses, and needs `heap_fn_addr_ne` in Iris
  proofs.

**D10. `exec_funₛ`'s layout and `pbrel` placeholder.**
- (a) *Recommended.* Leave them (`MPtr`, `∃ w, fbs_decode MPtr fbs w`). They are vacuous,
  since closures have no bytes.
- (b) Make `exec_funₛ` zero-sized (`zst_mty`, `pbrel` `fbs = []`). It is cleaner, and removes
  the `syn_nofn` caveat of `byte-prophecies.md` G2, but changes `syn_type` lemmas and
  `byte-prophecies.md`'s table (`:211`). Do it as a separate cleanup if wanted.

## 5. Examples (`typing/examples/fn_ptr.v`)

```rust
fn inc(x: i32) -> i32 { x.wrapping_add(1) }
fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
fn main() { let p: fn(i32) -> i32 = inc; let r = apply(p, 41); }
```

The pointee type is "a function from `i32` to `i32` whose behaviour is the function value
`c`":

    Definition fz_spec : fn_spec [intₛ i32] (intₛ i32) (funₛ (intₛ i32) (intₛ i32)) :=
      λ c post _ '-[z], λ mask π, post (c z) mask π.
    Notation fz := ((fn(∅; int_ty i32) → int_ty i32) fz_spec).

    Definition inc_f : val := fn: ["x"] :=
      let: "r" := UnOp … (wrapping add) in return: ["r"].
    Lemma inc_type : typed_val inc_f fz (inc_f, λ z, int_wrap i32 (z + 1)).

    Definition apply_f : val := fn: ["f"; "x"] :=
      let: "g" :=ᶠ *"f" in
      letcall: "r" := "g" ["x"] in return: ["r"].
    Definition apply_spec : fn_spec [at_thin_ptrₛ (exec_funₛ (funₛ (intₛ i32) (intₛ i32))); intₛ i32]
        (intₛ i32) () :=
      λ _ post _ '-[x; z], λ mask π, post (x.2.2 z) mask π.
    Lemma apply_type :
      typed_val apply_f ((fn(∅; fn_ptr_ty fz, int_ty i32) → int_ty i32) apply_spec) (apply_f, ()).
      (* type_let + type_fn_load_instr; type_letcall on "g" ◁ᶠ fz; type_jump *)

    Definition main_f : val := fn: [] :=
      let: "p" := &ᶠ inc_f in
      letcall: "r" := apply_f ["p"; #41] in return: [#☠].
      (* type_fn_alloc_val inc_type; ∀ l, … ; the result is int_wrap i32 42 *)

Further examples:
- **A function pointer in a box.** `Box<fn(i32) -> i32>`: `Alloc`, `Store MPtr` of the pointer,
  `Load MPtr` back, `*ᶠ`, call. Only generic rules (`own_ty`, place read / write) and the two
  new rules are used.
- **`Option<fn()>` with the null niche.** Match on `Some p`, call through `p`.
- **Comparison.** `let p := &ᶠ f; let q := p; p == q` gives `true` (`type_fn_ptr_eq_instr`).
  `&ᶠ f == &ᶠ f` gives `false`.
- **Language tests** (`lang/minirust_tests.v`):
  - `FnLoad` of an allocated pointer steps to its closure;
  - `FnLoad (addr_ptr a)` is stuck;
  - `FnLoad (l +ₗ 1)` is stuck;
  - a `Load` of non-zero size through a function pointer is stuck.

## 6. Staged plan

**Stage 1 — language and heap.** About 400–500 changed lines; a full rebuild (`lang/lang.v` is
at the root).
- `lang/lang.v` (about 150):
  - the record `state`, `σ_map`, and the renaming of `σ.1` / `σ.2` (29 sites);
  - `FnAlloc`, `FnLoad` and their contexts, with the `is_closed`, `subst`, `fill_item` and
    `expr_beq` cases;
  - `fn_addr_ok`, `block_unused`, `FnAllocS`, `FnAllocOomS`, `FnLoadS`;
  - `alloc_ok` on the state, with the two new conjuncts;
  - `fresh_block` over both domains;
  - the decidability of `∃ a, fn_addr_ok σ a` (as `alloc_ok_dec`, `:843`).
- `lang/heap.v` (about 150): `heapGS`, `fn_mapsto` / `↦ᶠ`, `fns_ok` in `heap_ctx`, the
  preservation by byte allocation and free, `heap_fn_alloc`, `heap_fn_lookup`,
  `heap_fn_addr_ne`, `heap_fn_data_ne`, `heap_fn_valid`, and the 14 renamings.
- `lang/races.v`: 12 renamings (about 15).
- `lang/lifting.v` (about 70): `wp_fn_alloc` (Löb), `wp_fn_load`, `wp_fn_eq_thin_ptr`, and the
  adapted `wp_alloc_bytes` / `wp_free_bytes`.
- `lang/adequacy.v` (about 15) and `typing/soundness.v` (3 sites): the ghost map and the
  initial state `State ∅ false ∅`.
- `lang/notation.v`: `&ᶠ`, `*ᶠ`, `let: f :=ᶠ *p in e`, `callptr:`.
- `lang/minirust_tests.v`: the tests of §5 (about 30).
- Expected not to change: the typing layer. It never looks at `σ`, except
  `typing/minirust_ops.v:780-836` (`heap_ctx σ` as an argument, unchanged).

**Stage 2 — the type and its rules.** New file `typing/fn_ptr.v`, about 250 lines.
- `fn_ptr_ty`, with `Copy`, `Send`, `Sync`, `resolve` and `NonExpansive`;
- the value lemmas (`fn_ptr_ty_val`, `_inv`);
- `type_fn_alloc_instr`, `type_fn_alloc_val`, `type_fn_load_instr`;
- `tctx_fn_ptr_to_ptr`, `type_fn_ptr_eq_instr`;
- `type_letcall_ptr` (and `type_call_ptr`).

**Stage 3 — examples, documentation, interface.** About 250 lines.
- `typing/examples/fn_ptr.v`: `inc`, `apply`, `main`; the box; `Option<fn>`; the comparison.
- `design_docs/minirust-ops.md`: the `FnPointer` row and the deviations of §3.10.
- `design_docs/minirust-memory-model.md`: a note at decision 3 / C1.
- `tools/interface/manifest.txt`: `FnAllocS`, `FnAllocOomS`, `FnLoadS`, `fn_ptr_ty`, the rules
  and the instances; regenerate `design_docs/interface.md`.

**Stage 4 (optional) — D1 (b) static table, D10 (b) cleanup.** About 300 lines and about 100
lines.

Order: stage 1 → full build → commit → stage 2 → build → commit → stage 3, including
`make interface` → commit. Each stage is pushed to `share`.

## 7. Implementation (2026-11-17, branch `fn-ptr`, stages 1–3)

User decisions: D1–D10 all (a). Stage 4 (static table, `exec_funₛ` cleanup) is not done.

**Stage 1 (language, heap, WP).**
- `lang/lang.v`: `Record state := State { st_mem; st_lock; st_fns }` (all `σ.1`/`σ.2` renamed;
  the byte-changing steps build `State (…) σ.(st_lock) σ.(st_fns)`); `FnAlloc`/`FnLoad` with
  `FnAllocCtx`/`FnLoadCtx`; `fn_addrs_free`, `fn_addr_ok`, `block_unused`; `FnAllocS`,
  `FnAllocOomS`, `FnLoadS` as in §3.3; `alloc_ok` takes the state and has the two new
  conjuncts (`σ.(st_fns) !! l.1 = None`, `fn_addrs_free σ l.2 n`); `fresh_block` over both
  heaps (`fresh_block_fns`, `fresh_block_unused`); `fn_addr_ok_dec`; `state_inhabited`
  (needed by Iris's pure steps).
- `lang/heap.v`: `heap_fns_inG`/`heap_fns_name` in `heapGS`; `fns_ok` (§3.1);
  `heap_ctx σ` has `ghost_map_auth heap_fns_name 1 σ.(st_fns)` as its last conjunct.
  **Deviation (internal):** `fns_ok σ` is a third conjunct of `heap_freeable_rel σ hF`
  (instead of a separate `⌜fns_ok σ⌝` in `heap_ctx`), so the byte steps keep it through the
  existing `heap_freeable_rel_*` lemmas (`heap_freeable_rel_dom` now concludes for
  `State σA' b σ.(st_fns)`; new `fns_ok_init_mem`, `fns_ok_free_mem`). `l ↦ᶠ f`
  (`fn_mapsto`, persistent, timeless); `heap_fn_alloc`, `heap_fn_lookup`, `heap_fn_valid`,
  `heap_fn_addr_ne`, `heap_fn_data_ne` as in §3.4. The unused `heap_freeable_rel_stable` and
  `lookup_init_mem_prev` were deleted.
- `lang/lifting.v`: `wp_fn_alloc`, `wp_fn_load`, `wp_fn_eq_thin_ptr` (§3.5), and
  `wp_fn_alloc_ne` (new: given `l0 ↦ᶠ f0`, the new allocation has a different address; used
  by the test `&ᶠ f == &ᶠ f = false`).
- `lang/tactics.v` (reification; `FnLoad` of a value is atomic, `FnAlloc` is not),
  `lang/races.v` (renaming only), `lang/adequacy.v` (ghost map, initial state
  `State ∅ false ∅`), `typing/soundness.v` (initial state), `typing/programs_util_atomic.v`
  (the global lock lemmas destruct the new conjunct).
- `lang/notation.v`: `&ᶠ e`, `*ᶠ e`, `let: x :=ᶠ * p in e`, `callptr: p args → k`,
  `letcallptr: x := p args in e`.
- `lang/minirust_tests.v`: `test_fn_alloc_load`, `test_fn_alloc_ne` (two `&ᶠ` of the same
  closure differ), `test_fn_load_no_provenance`, `test_fn_load_offset`, `test_fn_load_bytes`.

**Stage 2 (`typing/fn_ptr.v`).** `fn_ptr_ty` (§3.6), `fn_ptr_ty_ne`, `fn_ptr_copy`,
`fn_ptr_send` (if `Send fty`), `fn_ptr_sync` (if `Send fty`), `fn_ptr_resolve`,
`fn_ptr_ty_val(_inv)`; `type_fn_alloc_instr` (D8 (a), for `fn u fp spec`),
`type_fn_load_instr`, `tctx_fn_ptr_to_ptr`, `type_fn_ptr_eq_instr`, `type_letcall_ptr`.
Deviations from §3.7/§3.8:
- `tctx_fn_ptr_to_ptr` is stated on the singleton contexts `+[p ◁ᵥ fn_ptr_ty fty]` →
  `+[p ◁ᵥ ptr_ty]` (as `tctx_rptr_to_ptr`); frame it with `tctx_incl_frame_*`.
- `type_letcall_ptr` consumes the pointer (keep a copy with `copy_val_tctx_incl`); its
  specification is the pointee's at `trp.2.2`.
- Not done: `type_fn_alloc_val` (the example `main` types the closure literal with
  `typed_val` through `type_let`, then `type_fn_alloc_instr`) and `type_call_ptr` (the
  notation `callptr:` exists, without a rule; `letcallptr:` is the supported form).

**Stage 3.** `typing/examples/fn_ptr.v`: `inc_type`, `apply_type` (`type_letcall_ptr`),
`main_f_type` (`apply(inc, 41)` returns `42`), `same_ptr_type` (`p == p` is `true`),
`call_boxed_type` (a function pointer read out of a `Box`), `call_opt_type`
(`Option<fn(i32) -> i32>` with the null niche; imports `examples/niche.v` for the size and
alignment lemmas). `&ᶠ f == &ᶠ f = false` is the language test `test_fn_alloc_ne` (at the
typed level the two locations are demonic, so only `bool_decide (l1 = l2)` is known).
`design_docs/minirust-ops.md` (the `FnPointer` row and the deviations of §3.10),
`design_docs/minirust-memory-model.md` (decision 3), the manifest and `interface.md`.
