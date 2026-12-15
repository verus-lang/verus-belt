From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type programs cont int unit value_ctx minirust_ops function fn_ptr own shr_bor place_read place_pshr vplace dyn dyn_rules.
From lrust.typing Require Import place_own place_fat place_share place_share_comp place_puniq uniq_bor.
From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".
Open Scope Z_scope.

(** * Trait objects ([typing/dyn.v], [typing/dyn_rules.v], [design_docs/vtables.md] §10)

```
trait Shape { fn area(&self) -> u32; }
impl Shape for u32 { fn area(&self) -> u32 { *self * *self } }   // a square of side [*self]
impl Shape for Len { fn area(&self) -> u32 { self.0 } }          // struct Len(u32)
fn total(a: &dyn Shape, b: &dyn Shape) -> u32 { a.area() + b.area() }
fn two(x: &u32, y: &Len) -> u32 { total(x, y) }
fn boxed(b: Box<u32>) { let d: Box<dyn Shape> = b; drop(d) }
fn boxed_area(b: Box<dyn Shape>) -> u32 { let r = b.area(); drop(b); r }
fn boxed_mut(mut b: Box<dyn Shape>) { { let s: &mut dyn Shape = &mut *b; } drop(b) }
```
The model of a shape is its area ([shape_tr] over [u32ₛ]); the impls are [u32t] with the
views [sq_vw] ([s ↦ s * s]) and [idₛ] ([Len] is represented by its field). [total] calls the
method through the vtables ([type_letcall_dyn_shr]); its specification sees the models only.
[two] allocates the vtables ([type_vt_alloc_instr]) and unsizes the references
([type_unsize_dyn_shr_instr]); the result is [x * x + y]. [boxed] unsizes a box
([type_unsize_dyn_own_instr]) and frees it with the size of its vtable
([type_delete_own_dyn_instr]). [boxed_area] calls the method through a [Box<dyn Shape>]
([&*b] at the fat root of the box place). [boxed_mut] borrows the trait object of a box
mutably ([&mut *b] at the fat root of the box place) and drops the borrow. *)

Section dyn_examples.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).

  Definition area_spec : pred' Z → (Mask → proph_asn → Prop) → Z →
      plist indep_interp_of_syn_type [] → Mask → proph_asn → Prop :=
    λ post _ m _, λ mask π, int_in_range u32 m ∧ post m mask π.
  Definition area_sig : method_sig u32ₛ :=
    MSig (𝔐:=u32ₛ) RShr [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec.
  Definition shape_tr : trait_spec u32ₛ := TraitSpec [area_sig].
  Definition mk0 : markers := Markers false false.
  Notation shape_ty := (dyn_ty shape_tr static mk0).

  Program Definition sq_vw : u32ₛ →ₛ u32ₛ := {|
    syn_type_morphism_fn := λ s, s * s;
    syn_type_morphism_proph_fn := λ s, s * s;
  |}.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.

  Definition sq_area_f : val :=
    fn: ["s"] :=
      let: "x" := !ᶜ{MInt u32} "s" in
      let: "r" := BinOp (IntOp IMulUnchecked u32) "x" "x" in
      return: ["r"].

  Lemma sq_area_type : typed_val sq_area_f (impl_fn area_sig u32t sq_vw) (sq_area_f, ()).
  Proof.
    unfold sq_area_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ u32ₛ] u32ₛ unitₛ false ()
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) +[&shr{κ} u32t]%T u32t%T AtomicClosed) _ _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      tylet (apply (type_read_place_instr _ _ _ vs (PShr κ PHole) (OfTy u32t) u32t static);
        [by split|apply _|solve_typing]).
      iIntros (vx). simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u32t +[] vx). }
      tylet (apply (type_mul_unchecked_instr u32 vx vx)).
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l s] []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /area_spec /=. done.
  Qed.

  (** [struct Len(u32)] (represented as its field): its area is its length. *)
  Definition len_area_f : val :=
    fn: ["s"] :=
      let: "x" := !ᶜ{MInt u32} "s" in
      return: ["x"].

  Lemma len_area_type : typed_val len_area_f (impl_fn area_sig u32t idₛ) (len_area_f, ()).
  Proof.
    unfold len_area_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ u32ₛ] u32ₛ unitₛ false ()
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) +[&shr{κ} u32t]%T u32t%T AtomicClosed) _ _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      tylet (apply (type_read_place_instr _ _ _ vs (PShr κ PHole) (OfTy u32t) u32t static);
        [by split|apply _|solve_typing]).
      iIntros (vx). simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l s] []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /area_spec /=. naive_solver.
  Qed.

  (*
  ```
  fn total(a: &dyn Shape, b: &dyn Shape) -> u32 { a.area() + b.area() }
  ```
  *)
  Definition total_f : val :=
    fn: ["a"; "b"] :=
      letcalldyn: "ra" := "a" .{0%nat} [] in
      letcalldyn: "rb" := "b" .{0%nat} [] in
      let: "r" := BinOp (IntOp IAddUnchecked u32) "ra" "rb" in
      return: ["r"].

  Definition total_spec : fn_spec [at_locₛ (dynₛ u32ₛ); at_locₛ (dynₛ u32ₛ)] u32ₛ () :=
    λ _ post _ '-[a; b], λ mask π,
      int_in_range u32 (dyn_model (𝔐:=u32ₛ) a.2) ∧ int_in_range u32 (dyn_model (𝔐:=u32ₛ) b.2) ∧
      int_in_range u32 (dyn_model (𝔐:=u32ₛ) a.2 + dyn_model (𝔐:=u32ₛ) b.2) ∧
      post (dyn_model (𝔐:=u32ₛ) a.2 + dyn_model (𝔐:=u32ₛ) b.2) mask π.

  Lemma total_type :
    typed_val total_f ((fn<κ>(∅; &shr{κ} shape_ty, &shr{κ} shape_ty) → u32t) total_spec)
      (total_f, ()).
  Proof.
    unfold total_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ (dynₛ u32ₛ); at_locₛ (dynₛ u32ₛ)] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} shape_ty; &shr{κ} shape_ty]%T u32t%T AtomicClosed) total_spec _
      [BNamed "a"; BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [va [vb []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ va []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (ra). simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vb []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (rb). simpl_subst.
      tylet (apply (type_add_unchecked_instr u32 ra rb)).
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a [b []]] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /area_spec /total_spec /=. done.
  Qed.

  (** [&ᶠ] of the function of a method. *)
  Local Lemma type_impl_fn_alloc_instr (ms: method_sig u32ₛ) (ty: type u32ₛ) vw p E L I :
    typed_instr E L I +[p ◁ᶠ impl_fn ms ty vw] (FnAlloc p)
      (λ v, +[v ◁ᵥ fn_ptr_ty (impl_fn ms ty vw); p ◁ᶠ impl_fn ms ty vw])
      (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).
  Proof. apply type_fn_alloc_instr. Qed.

  (*
  ```
  fn two(x: &u32, y: &Len) -> u32 { total(x, y) }   // impl Shape for u32 (a square), for Len
  ```
  The vtables of the two impls are allocated ([type_vt_alloc_instr], from the function
  pointers of their methods); the references are unsized to [&dyn Shape]
  ([type_unsize_dyn_shr_instr]).
  *)
  Definition two_f : val :=
    fn: ["x"; "y"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "fl" := len_area_f in
      let: "pl" := &ᶠ "fl" in
      let: "vl" := VtAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["pl"]) in
      let: "dx" := MkTuple ["x"; "vs"] in
      let: "dy" := MkTuple ["y"; "vl"] in
      let: "t" := total_f in
      letcall: "r" := "t" ["dx"; "dy"] in
      return: ["r"].

  Definition two_spec : fn_spec [at_locₛ u32ₛ; at_locₛ u32ₛ] u32ₛ () :=
    λ _ post _ '-[x; y], λ mask π,
      int_in_range u32 (x.2 * x.2) ∧ int_in_range u32 y.2 ∧ int_in_range u32 (x.2 * x.2 + y.2) ∧
      post (x.2 * x.2 + y.2) mask π.

  Lemma two_type :
    typed_val two_f ((fn<κ>(∅; &shr{κ} u32t, &shr{κ} u32t) → u32t) two_spec) (two_f, ()).
  Proof.
    unfold two_f. unlock.
    opose proof (@type_fn _ _ _ [at_locₛ u32ₛ; at_locₛ u32ₛ] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} u32t; &shr{κ} u32t]%T u32t%T AtomicClosed) two_spec _
      [BNamed "x"; BNamed "y"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vx [vy []]]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t sq_vw vfs)).
      iIntros (vps). simpl_subst.
      tyapply type_let. { apply (type_vt_alloc_instr shape_tr u32t sq_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). simpl_subst.
      tyapply type_let. { apply len_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfl). simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t idₛ vfl)).
      iIntros (vpl). simpl_subst.
      tyapply type_let. { apply (type_vt_alloc_instr shape_tr u32t idₛ [vpl: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvl). simpl_subst.
      tylet (apply (type_unsize_dyn_shr_instr shape_tr static mk0 u32t sq_vw κ vx vvs);
        [solve_typing|solve_typing|solve_typing|done|done]).
      iIntros (vdx). simpl_subst.
      tylet (apply (type_unsize_dyn_shr_instr shape_tr static mk0 u32t idₛ κ vy vvl);
        [solve_typing|solve_typing|solve_typing|done|done]).
      iIntros (vdy). simpl_subst.
      tyapply type_let. { apply total_type. } { solve_typing. } { reflexivity. }
      iIntros (vt). simpl_subst.
      iApply (type_letcall κ (λ κ, FP ∅ +[&shr{κ} shape_ty; &shr{κ} shape_ty]%T u32t%T AtomicClosed)
        total_spec vt [vdx: expr; vdy: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_cons_just, resolve_tctx_cons_just, resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [x [y []]] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /two_spec /total_spec /=. auto.
  Qed.

  (*
  ```
  fn boxed(b: Box<u32>) { let d: Box<dyn Shape> = b; drop(d) }
  ```
  The box is unsized ([type_unsize_dyn_own_instr]) and freed with the size and the alignment
  of its vtable ([type_delete_own_dyn_instr]).
  *)
  Definition boxed_f : val :=
    fn: ["b"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := MkTuple ["b"; "vs"] in
      delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp "d"); UnOp (AlignOfOp LSDyn) (UnOp MetaOp "d");
        UnOp ThinPtrOp "d"];;
      let: "r" := MkTuple [] in
      return: ["r"].

  Definition boxed_spec : fn_spec [boxₛ u32ₛ] unitₛ () := λ _ post _ _, λ mask π, post () mask π.

  Lemma boxed_type :
    typed_val boxed_f ((fn(∅; own_ty (ty_bsize u32t) u32t) → unit_ty) boxed_spec) (boxed_f, ()).
  Proof.
    unfold boxed_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ u32ₛ] unitₛ () false ()
      (λ _: (), FP ∅ +[own_ty (ty_bsize u32t) u32t]%T unit_ty%T AtomicClosed) boxed_spec _
      [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t sq_vw vfs)).
      iIntros (vps). simpl_subst.
      tyapply type_let. { apply (type_vt_alloc_instr shape_tr u32t sq_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). simpl_subst.
      tylet (apply (type_unsize_dyn_own_instr shape_tr static mk0 u32t sq_vw (ty_bsize u32t) vb vvs);
        [done|solve_typing|solve_typing|done|done]).
      iIntros (vd). simpl_subst.
      tyapply type_seq. { apply (type_delete_own_dyn_instr shape_tr static mk0 0 vd). }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_cons_just, resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /boxed_spec /=. auto.
  Qed.
  (*
  ```
  fn boxed_area(b: Box<dyn Shape>) -> u32 { let r = b.area(); drop(b); r }
  ```
  The box is an owned place whose leaf at the root is the trait object
  ([tctx_own_to_oplace_gen]: a fat root); [&*b] shares it whole ([type_share_place_instr] at
  [POwn 0 PHole]: the shared reference is the wide pointer [b] itself), the method is called
  through the reference ([type_letcall_dyn_shr]), and after the lifetime the box is unblocked
  ([unblock_tctx_oplace_shr]) and freed with the size and the alignment of its vtable
  ([type_delete_own_dyn_instr]).
  *)
  Definition boxed_area_f : val :=
    fn: ["b"] :=
      Newlft;;
      let: "s" := &ˢ "b" in
      letcalldyn: "r" := "s" .{0%nat} [] in
      Endlft;;
      delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp "b"); UnOp (AlignOfOp LSDyn) (UnOp MetaOp "b");
        UnOp ThinPtrOp "b"];;
      return: ["r"].

  Definition boxed_area_spec : fn_spec [boxₛ (dynₛ u32ₛ)] u32ₛ () :=
    λ _ post _ '-[b], λ mask π, int_in_range u32 (dyn_model (𝔐:=u32ₛ) b.2) ∧
      post (dyn_model (𝔐:=u32ₛ) b.2) mask π.

  Lemma boxed_area_type :
    typed_val boxed_area_f ((fn(∅; own_ty 0 shape_ty) → u32t) boxed_area_spec) (boxed_area_f, ()).
  Proof.
    unfold boxed_area_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ (dynₛ u32ₛ)] u32ₛ () false ()
      (λ _: (), FP ∅ +[own_ty 0 shape_ty]%T u32t%T AtomicClosed) boxed_area_spec _
      [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 shape_ty). by right. }
      tyapply (type_newlft []). iIntros (κ).
      tylet (eapply (type_share_place_instr _ _ _ vb (POwn 0 PHole) κ (OfTy shape_ty) shape_ty);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vs). simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vs []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (vr). simpl_subst.
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply (unblock_tctx_oplace_shr _ _ _ PHole shape_ty).
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_oplace_to_own. }
      tyapply type_seq. { apply (type_delete_own_dyn_instr shape_tr static mk0 0 vb). }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /boxed_area_spec /area_spec /=.
    intros [Hi Hp]. split; [done|]. intros [r [y []]] [Hr [Hy _]]. subst. done.
  Qed.
  (*
  ```
  fn boxed_mut(mut b: Box<dyn Shape>) { { let s: &mut dyn Shape = &mut *b; } drop(b) }
  ```
  [&mut *b] borrows the trait object at the fat root of the box place
  ([type_borrow_place_instr] at [POwn 0 PHole]: the unique borrow is the wide pointer [b]
  itself); the borrow is dropped ([uniq_resolve]), and after the lifetime the box is unblocked
  ([unblock_tctx_oplace]) and freed ([type_delete_own_dyn_instr]).
  *)
  Definition boxed_mut_f : val :=
    fn: ["b"] :=
      Newlft;;
      let: "s" := &ᵘ "b" in
      Skip;;
      Endlft;;
      delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp "b"); UnOp (AlignOfOp LSDyn) (UnOp MetaOp "b");
        UnOp ThinPtrOp "b"];;
      let: "r" := MkTuple [] in
      return: ["r"].

  Definition boxed_mut_spec : fn_spec [boxₛ (dynₛ u32ₛ)] unitₛ () :=
    λ _ post _ _, λ mask π, post () mask π.

  Lemma boxed_mut_type :
    typed_val boxed_mut_f ((fn(∅; own_ty 0 shape_ty) → unit_ty) boxed_mut_spec) (boxed_mut_f, ()).
  Proof.
    unfold boxed_mut_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ (dynₛ u32ₛ)] unitₛ () false ()
      (λ _: (), FP ∅ +[own_ty 0 shape_ty]%T unit_ty%T AtomicClosed) boxed_mut_spec _
      [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 shape_ty). by right. }
      tyapply (type_newlft []). iIntros (β).
      tylet (apply (type_borrow_place_instr _ _ _ vb (POwn 0 PHole) β shape_ty); [done|solve_typing..]).
      iIntros (vs). simpl_subst.
      tyapply type_seq.
      { apply (type_resolve_val_instr vs (&uniq{β} shape_ty)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply (unblock_tctx_oplace _ _ _ PHole shape_ty); [solve_typing|]. apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl. { apply tctx_oplace_to_own. }
      tyapply type_seq. { apply (type_delete_own_dyn_instr shape_tr static mk0 0 vb). }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vr). simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /trans_lower /tr_ret /boxed_mut_spec /=.
    intros Hp m1 _ _ [x' []] _. done.
  Qed.
End dyn_examples.
