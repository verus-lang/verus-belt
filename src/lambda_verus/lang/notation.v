From lrust.lang Require Export lang.
Set Default Proof Using "Type".

(** The MiniRust values of the integers, booleans and pointers, so that [#4], [#true] and
    [#l] are [VInt 4], [VBool true] and [VPtr l]. *)
Coercion VInt : Z >-> Value.
Coercion VBool : bool >-> Value.
Coercion VPtr : thin_ptr >-> Value.

Coercion App : expr >-> Funclass.
Coercion of_val : val >-> expr.

Coercion Var : string >-> expr.

Notation "[ ]" := (@nil expr) : expr_scope.
Notation "[ x ]" := (@cons expr x%E (@nil expr)) : expr_scope.
Notation "[ x1 ; x2 ; .. ; xn ]" :=
  (@cons expr x1%E (@cons expr x2%E
        (..(@cons expr xn%E (@nil expr))..))) : expr_scope.

(* No scope for the values, does not conflict and scope is often not inferred
properly. *)
Notation "# l" := (MLitV l%Z%V%L) (at level 8, format "# l").
Notation "# l" := (MLit l%Z%V%L) (at level 8, format "# l") : expr_scope.

(** Syntax inspired by Coq/Ocaml. Constructions with higher precedence come
    first. *)
Notation "case: e0 'of' el" := (Case e0%E el%E)
  (at level 102, e0, el at level 150) : expr_scope.
Notation "if: e1 'then' e2 'else' e3" := (If e1%E e2%E e3%E)
  (at level 102, e1, e2, e3 at level 150) : expr_scope.
(** The unit value (MiniRust's [()]): the result of the instructions without a result. *)
Notation "☠" := (VTuple []) : val_scope.
Notation "e1 * e2" := (BinOp MultOp e1%E e2%E)
  (at level 40, left associativity) : expr_scope.
Notation "e1 ≤ e2" := (BinOp LeOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 = e2" := (BinOp EqOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 < e2" := (BinOp LtOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 > e2" := (BinOp GtOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 ≥ e2" := (BinOp GeOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation "e1 ≠ e2" := (BinOp NeOp e1%E e2%E)
  (at level 70) : expr_scope.
Notation NdBool := (#(VInt 0) ≤ NdInt)%E.
Notation "rec: f xl := e" := (Rec f%binder xl%binder e%E)
  (at level 102, f, xl at level 1, e at level 200) : expr_scope.
Notation "rec: f xl := e" := (locked (RecV f%binder xl%binder e%E))
  (at level 102, f, xl at level 1, e at level 200) : val_scope.
Notation "!ᶜ{ m } e" := (read_copy m e%E)
  (at level 9, m at level 200, e at level 9, format "!ᶜ{ m }  e") : expr_scope.
Notation "!ᵐ{ m } e" := (read_move m e%E)
  (at level 9, m at level 200, e at level 9, format "!ᵐ{ m }  e") : expr_scope.
Notation "e1 <-{ m } e2" := (write m e1%E e2%E)
  (at level 80, m at level 200, format "e1  <-{ m }  e2") : expr_scope.
Notation "e1 <-ᵇ{ n } e2" := (memcpy n e1%E e2%E)
  (at level 80, n at level 200, format "e1  <-ᵇ{ n }  e2") : expr_scope.
Notation "&ˢ e" := (share e%E)
  (at level 9, e at level 9, format "&ˢ  e") : expr_scope.
Notation "&ᵘ e" := (borrow_uniq e%E)
  (at level 9, e at level 9, format "&ᵘ  e") : expr_scope.
Notation "e1 +ₗ e2" := (BinOp OffsetOp e1%E e2%E)
  (at level 50, left associativity) : expr_scope.

(** Derived notions. The notations for let and seq are stated
explicitly instead of relying on the Notations Let and Seq as defined
above. This is needed because App is a coercion, and these
notations are otherwise not pretty printed back accordingly. *)

Notation "λ: xl , e" := (Lam xl%binder e%E)
  (at level 102, xl at level 1, e at level 200) : expr_scope.
Notation "λ: xl , e" := (locked (LamV xl%binder e%E))
  (at level 102, xl at level 1, e at level 200) : val_scope.

(** A function takes two continuations before its arguments: the return continuation
    ["return"] (one argument, the result) and the unwind continuation ["unwind"] (no
    argument), see [design_docs/unwinding.md]. *)
Notation "fnrec: f xl := e" := (rec: f (BNamed "return" :: BNamed "unwind" :: xl) := e)%E
  (at level 102, f, xl at level 1, e at level 200) : expr_scope.
Notation "fnrec: f xl := e" := (rec: f (BNamed "return" :: BNamed "unwind" :: xl) := e)%V
  (at level 102, f, xl at level 1, e at level 200) : val_scope.
Notation "fn: xl := e" := (fnrec: <> xl := e)%E
  (at level 102, xl at level 1, e at level 200) : expr_scope.
Notation "fn: xl := e" := (fnrec: <> xl := e)%V
  (at level 102, xl at level 1, e at level 200) : val_scope.

Notation "let: x := e1 'in' e2" :=
  ((Lam (@cons binder x%binder nil) e2%E) (@cons expr e1%E nil))
  (at level 102, x at level 1, e1, e2 at level 150) : expr_scope.
Notation "e1 ;; e2" := (let: <> := e1 in e2)%E
  (at level 100, e2 at level 200, format "e1  ;;  e2") : expr_scope.
(* These are not actually values, but we want them to be pretty-printed. *)
Notation "let: x := e1 'in' e2" :=
  (LamV (@cons binder x%binder nil) e2%E (@cons expr e1%E nil))
  (at level 102, x at level 1, e1, e2 at level 150) : val_scope.
Notation "e1 ;; e2" := (let: <> := e1 in e2)%V
  (at level 100, e2 at level 200, format "e1  ;;  e2") : val_scope.

Notation "jump: k el" := (App (Seq Skip k%V) el%E)
  (at level 100, k at level 1, el at level 10) : expr_scope.
Notation "return: el" := (jump: (Var "return") el%E)%E
  (at level 100, el at level 10) : expr_scope.
(** Unwinding (Rust's [panic!()], or MIR's [UnwindResume]): a jump to the unwind
    continuation, without arguments. *)
Notation "unwind:" := (jump: (Var "unwind") [])%E : expr_scope.
Notation "letcont: k xl := e1 'in' e2" :=
  ((Lam (@cons binder k%binder nil) e2%E) [Rec k%binder xl%binder e1%E])
  (at level 102, k, xl at level 1, e1, e2 at level 150) : expr_scope.
Notation "withcont: k1 : e1 cont: k2 xl := e2" :=
  ((Lam (@cons binder k1%binder nil) e1%E) [Rec k2%binder ((fun _ : eq k1%binder k2%binder => xl%binder) eq_refl) e2%E])
  (only parsing, at level 151, k1, k2, xl at level 1, e2 at level 150) : expr_scope.

(** A call with return continuation [k] and unwind continuation [ku]; without [ku], the
    unwind continuation is a dummy (a callee that may not unwind never jumps to it). *)
Notation "call: f args → k ⇝ ku" :=
  (App f%E ((λ: [BNamed "_r"], Seq Skip (App k%E [Var "_r"]))%E ::
    (λ: [], Seq Skip (App ku%E []))%E :: args%E))
  (at level 102, f, args, k, ku at level 1) : expr_scope.
Notation "call: f args → k" :=
  (App f%E ((λ: [BNamed "_r"], Seq Skip (App k%E [Var "_r"]))%E ::
    (λ: [], Seq Skip (App (λ: [], #☠)%E []))%E :: args%E))
  (at level 102, f, args, k at level 1) : expr_scope.
Notation "letcall: x := f args 'in' e" :=
  (letcont: (BNamed "_k") (@cons binder x%binder nil) := e%E in
    call: f%E args%E → (Var "_k"))%E
  (at level 102, x, f, args at level 1, e at level 150) : expr_scope.



(** Function pointers ([design_docs/function-pointers.md]): [&ᶠ e] is a pointer to a new
    function allocation of the closure [e] ([FnAlloc]); [*ᶠ e] is the closure of the
    function pointer [e] ([FnLoad]); [let: f :=ᶠ *p in e] binds it. *)
Notation "&ᶠ e" := (FnAlloc e%E)
  (at level 9, e at level 9, format "&ᶠ  e") : expr_scope.
Notation "*ᶠ e" := (FnLoad e%E)
  (at level 9, e at level 9, format "*ᶠ  e") : expr_scope.
Notation "let: x :=ᶠ * p 'in' e" :=
  ((Lam (@cons binder x%binder nil) e%E) (@cons expr (FnLoad p%E) nil))
  (at level 102, x at level 1, p at level 9, e at level 150,
   format "let:  x  :=ᶠ  * p  'in'  e") : expr_scope.

(** A call through the function pointer [p]: its closure is bound to ["_f"], then called. *)
Notation "callptr: p args → k" :=
  (let: "_f" :=ᶠ * p in call: (Var "_f") args → k)%E
  (at level 102, p, args, k at level 1) : expr_scope.
Notation "letcallptr: x := p args 'in' e" :=
  (let: "_f" :=ᶠ * p in letcall: x := (Var "_f") args in e)%E
  (at level 102, x, p, args at level 1, e at level 150) : expr_scope.
