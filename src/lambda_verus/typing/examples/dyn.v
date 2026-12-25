From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type programs cont int unit value_ctx minirust_ops function fn_ptr own shr_bor place_read place_pshr vplace dyn dyn_rules unsize_dyn.
From lrust.typing Require Import place_own place_fat place_share place_share_comp place_puniq place_write uniq_bor.
From lrust.typing Require Import slice_ty array slice place_proj_rules tyapply.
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
trait Scale { fn scale(&mut self, k: u32); }
impl Scale for u32 { fn scale(&mut self, k: u32) { *self = *self * k } }
fn grow(b: &mut dyn Scale) { b.scale(2) }
fn boxed_scale(b: Box<u32>) { let mut d: Box<dyn Scale> = b; d.scale(3); drop(d) }
fn sum2(xs: &[Box<dyn Shape>; 2]) -> u32 { xs[0].area() + xs[1].area() }
```
The model of a shape is its area ([shape_tr] over [u32ₛ]); the impls are [u32t] with the
views [sq_vw] ([s ↦ s * s]) and [idₛ] ([Len] is represented by its field). [total] calls the
method through the vtables ([type_letcall_dyn_shr]); its specification sees the models only.
[two] allocates the vtables ([type_vtable_alloc_instr]) and unsizes the references
([type_unsize_dyn_shr_instr]); the result is [x * x + y]. [boxed] unsizes a box
([type_unsize_dyn_own_instr]) and frees it with the size of its vtable
([type_delete_own_dyn_instr]). [boxed_area] calls the method through a [Box<dyn Shape>]
([&*b] at the fat root of the box place). [boxed_mut] borrows the trait object of a box
mutably ([&mut *b] at the fat root of the box place) and drops the borrow. [Scale] has an
[&mut self] method over the model [(w, h)]; [grow] calls it through [&mut dyn Scale]
([type_letcall_dyn_uniq]), and [boxed_scale] through the trait object of a box. [sum2] calls
[area] through the trait objects of the boxes of an array below a shared reference ([&**xs[i]],
the whole pointee of a box shared below a shared reference). *)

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
      let: "x" := !ᶜ{MInt u32} (pe_addr ((PEVal "s") .*{u32ₛ})) in
      let: "r" := BinOp (IntOp IMulUnchecked u32) "x" "x" in
      return: ["r"].

  Lemma sq_area_type : typed_val sq_area_f (impl_fn area_sig u32t sq_vw) (sq_area_f, ()).
  Proof.
    unfold sq_area_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ u32ₛ] u32ₛ unitₛ false ()
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) +[&shr{κ} u32t]%T u32t%T AtomicClosed) _ _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      tylet (apply (type_read_place_instr _ _ _ vs (PShr κ PHole) (OfTy u32t) u32t static);
        [by split|apply _|solve_typing|solve_typing]).
      iIntros (vx). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyapply typed_body_tctx_incl. { apply (copy_val_tctx_incl u32t +[] vx). }
      tylet (apply (type_mul_unchecked_instr u32 vx vx)).
      iIntros (vr). pe_simpl_subst.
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
      let: "x" := !ᶜ{MInt u32} (pe_addr ((PEVal "s") .*{u32ₛ})) in
      return: ["x"].

  Lemma len_area_type : typed_val len_area_f (impl_fn area_sig u32t idₛ) (len_area_f, ()).
  Proof.
    unfold len_area_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ u32ₛ] u32ₛ unitₛ false ()
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) +[&shr{κ} u32t]%T u32t%T AtomicClosed) _ _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      tylet (apply (type_read_place_instr _ _ _ vs (PShr κ PHole) (OfTy u32t) u32t static);
        [by split|apply _|solve_typing|solve_typing]).
      iIntros (vx). pe_simpl_subst.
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

  Definition total_spec : fn_spec [at_thin_ptrₛ (dynₛ u32ₛ); at_thin_ptrₛ (dynₛ u32ₛ)] u32ₛ () :=
    λ _ post _ '-[a; b], λ mask π,
      int_in_range u32 (dyn_model (𝔐:=u32ₛ) a.2) ∧ int_in_range u32 (dyn_model (𝔐:=u32ₛ) b.2) ∧
      int_in_range u32 (dyn_model (𝔐:=u32ₛ) a.2 + dyn_model (𝔐:=u32ₛ) b.2) ∧
      post (dyn_model (𝔐:=u32ₛ) a.2 + dyn_model (𝔐:=u32ₛ) b.2) mask π.

  Lemma total_type :
    typed_val total_f ((fn<κ>(∅; &shr{κ} shape_ty, &shr{κ} shape_ty) → u32t) total_spec)
      (total_f, ()).
  Proof.
    unfold total_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ (dynₛ u32ₛ); at_thin_ptrₛ (dynₛ u32ₛ)] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} shape_ty; &shr{κ} shape_ty]%T u32t%T AtomicClosed) total_spec _
      [BNamed "a"; BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [va [vb []]]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ va []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (ra). pe_simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vb []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (rb). pe_simpl_subst.
      tylet (apply (type_add_unchecked_instr u32 ra rb)).
      iIntros (vr). pe_simpl_subst.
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
  Local Lemma type_impl_fn_alloc_instr {𝔐} (ms: method_sig 𝔐) (ty: type u32ₛ) vw p E L I :
    typed_instr E L I +[p ◁ᶠ impl_fn ms ty vw] (FnAlloc p)
      (λ v, +[v ◁ᵥ fn_ptr_ty (impl_fn ms ty vw); p ◁ᶠ impl_fn ms ty vw])
      (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).
  Proof. apply type_fn_alloc_instr. Qed.

  (*
  ```
  fn two(x: &u32, y: &Len) -> u32 { total(x, y) }   // impl Shape for u32 (a square), for Len
  ```
  The vtables of the two impls are allocated ([type_vtable_alloc_instr], from the function
  pointers of their methods); the references are unsized to [&dyn Shape]
  ([type_unsize_dyn_shr_instr]).
  *)
  Definition two_f : val :=
    fn: ["x"; "y"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "fl" := len_area_f in
      let: "pl" := &ᶠ "fl" in
      let: "vl" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["pl"]) in
      let: "dx" := BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (dynₛ u32ₛ)))) "x" "vs" in
      let: "dy" := BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (dynₛ u32ₛ)))) "y" "vl" in
      let: "t" := total_f in
      letcall: "r" := "t" ["dx"; "dy"] in
      return: ["r"].

  Definition two_spec : fn_spec [at_thin_ptrₛ u32ₛ; at_thin_ptrₛ u32ₛ] u32ₛ () :=
    λ _ post _ '-[x; y], λ mask π,
      int_in_range u32 (x.2 * x.2) ∧ int_in_range u32 y.2 ∧ int_in_range u32 (x.2 * x.2 + y.2) ∧
      post (x.2 * x.2 + y.2) mask π.

  Lemma two_type :
    typed_val two_f ((fn<κ>(∅; &shr{κ} u32t, &shr{κ} u32t) → u32t) two_spec) (two_f, ()).
  Proof.
    unfold two_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ u32ₛ; at_thin_ptrₛ u32ₛ] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} u32t; &shr{κ} u32t]%T u32t%T AtomicClosed) two_spec _
      [BNamed "x"; BNamed "y"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vx [vy []]]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). pe_simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t sq_vw vfs)).
      iIntros (vps). pe_simpl_subst.
      tyapply type_let. { apply (type_vtable_alloc_instr shape_tr u32t sq_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). pe_simpl_subst.
      tyapply type_let. { apply len_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfl). pe_simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t idₛ vfl)).
      iIntros (vpl). pe_simpl_subst.
      tyapply type_let. { apply (type_vtable_alloc_instr shape_tr u32t idₛ [vpl: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvl). pe_simpl_subst.
      tylet (apply (type_unsize_dyn_shr_instr shape_tr static mk0 u32t sq_vw κ vx vvs);
        [solve_typing|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vdx). pe_simpl_subst.
      tylet (apply (type_unsize_dyn_shr_instr shape_tr static mk0 u32t idₛ κ vy vvl);
        [solve_typing|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vdy). pe_simpl_subst.
      tyapply type_let. { apply total_type. } { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      iApply (type_letcall κ (λ κ, FP ∅ +[&shr{κ} shape_ty; &shr{κ} shape_ty]%T u32t%T AtomicClosed)
        total_spec vtable [vdx: expr; vdy: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). pe_simpl_subst.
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
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := BinOp (ConstructWideOp (syn_ptr_type (boxₛ (dynₛ u32ₛ)))) "b" "vs" in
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
    intros [] ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). pe_simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t sq_vw vfs)).
      iIntros (vps). pe_simpl_subst.
      tyapply type_let. { apply (type_vtable_alloc_instr shape_tr u32t sq_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). pe_simpl_subst.
      tylet (apply (type_unsize_dyn_own_instr shape_tr static mk0 u32t sq_vw (ty_bsize u32t) vb vvs);
        [done|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vd). pe_simpl_subst.
      tyapply type_seq. { apply (type_delete_own_dyn_instr shape_tr static mk0 0 vd). }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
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
      let: "s" := &ˢ (pe_ptr ((PEVal "b") .*{dynₛ u32ₛ})) in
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
    intros [] ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 shape_ty). by right. }
      tyapply (type_newlft []). iIntros (κ).
      tylet (eapply (type_share_place_instr _ _ _ vb (POwn 0 PHole) κ (OfTy shape_ty) shape_ty);
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vs). pe_simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vs []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (vr). pe_simpl_subst.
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
      let: "s" := &ᵘ (pe_ptr ((PEVal "b") .*{dynₛ u32ₛ})) in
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
    intros [] ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 shape_ty). by right. }
      tyapply (type_newlft []). iIntros (β).
      tylet (apply (type_borrow_place_instr _ _ _ vb (POwn 0 PHole) β shape_ty); [done|solve_typing..]).
      iIntros (vs). pe_simpl_subst.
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
      iIntros (vr). pe_simpl_subst.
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

  (*
  ```
  trait Scale { fn scale(&mut self, k: u32); }                      // model (w, h)
  impl Scale for u32 { fn scale(&mut self, k: u32) { *self = *self * k } }   // a square
  fn grow(b: &mut dyn Scale) { b.scale(2) }
  ```
  The model of a scalable shape is its width and height ([scale_tr] over [u32ₛ * u32ₛ]); the
  square [u32t] has the view [sq2_vw] ([s ↦ (s, s)]), prophecy-injective since a [u32] has no
  prophecy variable ([view_proph_inj_noproph]). [grow] calls the method through the unique
  borrow of the trait object ([type_letcall_dyn_uniq]): its specification learns the final
  model of the trait object.
  *)
  Notation pairₛ := (u32ₛ * u32ₛ)%ST.

  Definition scale_spec : pred' () → (Mask → proph_asn → Prop) → recv_arg RUniq pairₛ →
      plist indep_interp_of_syn_type [u32ₛ] → Mask → proph_asn → Prop :=
    λ post _ mm '-[k], λ mask π, int_in_range u32 (mm.1.1 * k) ∧ int_in_range u32 (mm.1.2 * k) ∧
      (mm.2 π = (mm.1.1 * k, mm.1.2 * k) → post () mask π).
  Definition scale_sig : method_sig pairₛ :=
    MSig (𝔐:=pairₛ) RUniq [u32ₛ] unitₛ (λ _, +[u32t]) (λ _, unit_ty) scale_spec.
  Definition scale_tr : trait_spec pairₛ := TraitSpec [scale_sig].
  Notation scale_ty := (dyn_ty scale_tr static mk0).

  Program Definition sq2_vw : u32ₛ →ₛ pairₛ := {|
    syn_type_morphism_fn := λ s, (s, s);
    syn_type_morphism_proph_fn := λ s, (s, s);
  |}.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.

  Lemma sq2_vw_proph_inj : view_proph_inj sq2_vw.
  Proof. by apply view_proph_inj_noproph. Qed.

  Definition sq_scale_f : val :=
    fn: ["s"; "k"] :=
      Skip;;
      let: "x" := !ᶜ{MInt u32} (pe_addr ((PEVal "s") .*{u32ₛ})) in
      let: "r" := BinOp (IntOp IMulUnchecked u32) "x" "k" in
      pe_addr ((PEVal "s") .*{u32ₛ}) <-{MInt u32} "r";;
      Skip;;
      let: "u" := MkTuple [] in
      return: ["u"].

  Lemma sq_scale_type : typed_val sq_scale_f (impl_fn scale_sig u32t sq2_vw) (sq_scale_f, ()).
  Proof.
    unfold sq_scale_f. unlock.
    opose proof (@type_fn _ _ _ [uniq_borₛ u32ₛ; u32ₛ] unitₛ unitₛ false ()
      (λ κ, FP (λ ϝ, [ϝ ⊑ₑ κ]) +[&uniq{κ} u32t; u32t]%T unit_ty%T AtomicClosed) _ _
      [BNamed "s"; BNamed "k"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs [vk []]]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_seq. { apply (type_uniq_to_vplace_instr _ _ _ vs κ u32t). }
      { solve_typing. } { reflexivity. }
      tylet (apply (type_read_place_instr _ _ _ vs (PUniq κ PHole) (OfTy u32t) u32t static);
        [by constructor|apply _|solve_typing|solve_typing]).
      iIntros (vx). pe_simpl_subst.
      tylet (apply (type_mul_unchecked_instr u32 vx vk)).
      iIntros (vr). pe_simpl_subst.
      tyapply type_seq.
      { eapply (type_write_place_instr _ _ _ vs vr (PUniq κ PHole) (OfTy u32t) u32t);
          [by apply pctx_wty_same|apply resolve_just|simpl; solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      tyapply typed_body_tctx_incl. { apply tctx_vplace_to_uniq. }
      tyapply type_seq.
      { apply (type_resolve_val_instr vs (&uniq{κ} u32t)). apply uniq_bor.uniq_resolve. solve_typing. }
      { solve_typing. } { reflexivity. }
      tyapply type_let. { apply type_val_unit_instr. } { apply tctx_extract_ctx_nil. } { reflexivity. }
      iIntros (vu). pe_simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [m [kk []]] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /scale_spec /=.
    destruct m as [[[[[l s] ξi] d0] g0] idx0]. simpl.
    intros (Hi & _ & Hp). split; [done|]. intros _ fb _ d g idx Hres. apply Hp.
    rewrite /uniq_util.uniq_bor_future /=. rewrite (uniq_util.uniq_prvar_app_irrel s (s * kk) ξi π).
    rewrite /uniq_prvar /uniq_cell_tyi. rewrite Hres. done.
  Qed.

  (*
  ```
  fn grow(b: &mut dyn Scale) { b.scale(2) }
  ```
  *)
  Definition grow_f : val :=
    fn: ["b"] :=
      let: "two" := MLit (VInt 2) in
      letcalldyn: "r" := "b" .{0%nat} [Var "two"] in
      return: ["r"].

  Definition grow_spec : fn_spec [uniq_borₛ (dynₛ pairₛ)] unitₛ () :=
    λ _ post _ '-[b], λ mask π,
      int_in_range u32 ((dyn_model (𝔐:=pairₛ) (uniq_util.uniq_bor_current b)).1 * 2) ∧
      int_in_range u32 ((dyn_model (𝔐:=pairₛ) (uniq_util.uniq_bor_current b)).2 * 2) ∧
      ((uniq_util.uniq_bor_future b π).2 =
        ((dyn_model (𝔐:=pairₛ) (uniq_util.uniq_bor_current b)).1 * 2,
         (dyn_model (𝔐:=pairₛ) (uniq_util.uniq_bor_current b)).2 * 2) → post () mask π).

  Lemma grow_type :
    typed_val grow_f ((fn<κ>(∅; &uniq{κ} scale_ty) → unit_ty) grow_spec) (grow_f, ()).
  Proof.
    unfold grow_f. unlock.
    opose proof (@type_fn _ _ _ [uniq_borₛ (dynₛ pairₛ)] unitₛ () false ()
      (λ κ, FP ∅ +[&uniq{κ} scale_ty]%T unit_ty%T AtomicClosed) grow_spec _
      [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v2). pe_simpl_subst.
      iApply (type_letcall_dyn_uniq scale_tr static mk0 0 [u32ₛ] unitₛ (λ _, +[u32t]) (λ _, unit_ty)
        scale_spec κ vb [v2: expr]);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|solve_typing|intros; solve_typing|
         solve_typing|].
      iIntros (vr). pe_simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /grow_spec /scale_spec /=.
    intros (H1 & H2 & Hp) fut Hfut. split; [done|]. split; [done|]. intros Hf. apply Hp.
    by rewrite -Hfut.
  Qed.

  (*
  ```
  fn boxed_scale(b: Box<u32>) { let mut d: Box<dyn Scale> = b; d.scale(3); drop(d) }
  ```
  The box is unsized ([type_unsize_dyn_own_instr]: [Scale] has an [&mut self] method, and the
  view [sq2_vw] is prophecy-injective, [sq2_vw_proph_inj]); [&mut *d] borrows its trait
  object ([type_borrow_place_instr] at [POwn 0 PHole]), the method is called through the
  borrow ([type_letcall_dyn_uniq]), and after the lifetime the box is unblocked and freed.
  *)
  Definition boxed_scale_f : val :=
    fn: ["b"] :=
      let: "fs" := sq_scale_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := BinOp (ConstructWideOp (syn_ptr_type (boxₛ (dynₛ pairₛ)))) "b" "vs" in
      Newlft;;
      let: "s" := &ᵘ (pe_ptr ((PEVal "d") .*{dynₛ pairₛ})) in
      let: "three" := MLit (VInt 3) in
      letcalldyn: "r" := "s" .{0%nat} [Var "three"] in
      Endlft;;
      delete [UnOp (SizeOfOp LSDyn) (UnOp MetaOp "d"); UnOp (AlignOfOp LSDyn) (UnOp MetaOp "d");
        UnOp ThinPtrOp "d"];;
      return: ["r"].

  Definition boxed_scale_spec : fn_spec [boxₛ u32ₛ] unitₛ () :=
    λ _ post _ '-[b], λ mask π, int_in_range u32 (b.2 * 3) ∧ post () mask π.

  Lemma boxed_scale_type :
    typed_val boxed_scale_f ((fn(∅; own_ty (ty_bsize u32t) u32t) → unit_ty) boxed_scale_spec)
      (boxed_scale_f, ()).
  Proof.
    unfold boxed_scale_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ u32ₛ] unitₛ () false ()
      (λ _: (), FP ∅ +[own_ty (ty_bsize u32t) u32t]%T unit_ty%T AtomicClosed) boxed_scale_spec _
      [BNamed "b"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros [] ϝ k ku wl. destruct wl as [vb []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_scale_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). pe_simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr scale_sig u32t sq2_vw vfs)).
      iIntros (vps). pe_simpl_subst.
      tyapply type_let. { apply (type_vtable_alloc_instr scale_tr u32t sq2_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). pe_simpl_subst.
      tylet (apply (type_unsize_dyn_own_instr scale_tr static mk0 u32t sq2_vw (ty_bsize u32t) vb vvs);
        [done|solve_typing|solve_typing|done|done|intros _; exact sq2_vw_proph_inj]).
      iIntros (vd). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]). apply (tctx_own_to_oplace_gen _ _ vd 0 scale_ty). by right. }
      tyapply (type_newlft []). iIntros (β).
      tylet (apply (type_borrow_place_instr _ _ _ vd (POwn 0 PHole) β scale_ty); [done|solve_typing..]).
      iIntros (vs). pe_simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr u32). apply (bool_decide_unpack _); by vm_compute. }
      { solve_typing. } { reflexivity. }
      iIntros (v3). pe_simpl_subst.
      iApply (type_letcall_dyn_uniq scale_tr static mk0 0 [u32ₛ] unitₛ (λ _, +[u32t]) (λ _, unit_ty)
        scale_spec β vs [v3: expr]);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|solve_typing|intros; solve_typing|
         solve_typing|].
      iIntros (vr). pe_simpl_subst.
      tyapply (type_endlft _ _ _ _ β).
      { solve_typing. }
      { apply unblock_tctx_cons_just. apply (unblock_tctx_oplace _ _ _ PHole scale_ty); [solve_typing|].
        apply unblock_tctx_cons_just, unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[_]).
        apply tctx_oplace_to_own. }
      tyapply type_seq. { apply (type_delete_own_dyn_instr scale_tr static mk0 0 vd). }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_cons_just, resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /trans_lower /tr_ret /boxed_scale_spec /scale_spec /=.
    intros [Hi Hp] _ l dd m1 Hm fut Hfut. rewrite Hm /=. split; [done|]. split; [done|].
    intros _ [[] [y [z []]]] _. done.
  Qed.

  (*
  ```
  fn sum2(xs: &[Box<dyn Shape>; 2]) -> u32 { xs[0].area() + xs[1].area() }
  ```
  Each call is through [&**xs[i]]: the box [&xs[i]] is shared ([type_share_proj_instr] at
  [[PjConstIndex i]] below the shared reference [xs]), the new reference is a place whose view
  is the box seen as an owned pointer to its trait object ([tctx_vplace_unfold_shr],
  [tctx_change_vplace_shr]), and the whole pointee of the box is shared below it
  ([type_share_place_instr] at [PShr κ (POwn 0 PHole)], [pctx_sbox]: the new reference is the
  fat pointer loaded from the box); then [type_letcall_dyn_shr].
  *)
  Notation box_shape := (own_ty 0 shape_ty).
  Local Instance array_len_2 : ArrayLen 2.
  Proof. apply array_len_small. lia. Qed.
  Definition box_shape_w : ~~(boxₛ (dynₛ u32ₛ)) :=
    ((inhabitant, []), ((((inhabitant, inhabitant), inhabitant), (0%nat, 0%nat)), 0%Z)).
  Local Instance box_shape_inhabited : Inhabited (~~(boxₛ (dynₛ u32ₛ))) := populate box_shape_w.
  Notation Kxs i := (PAsSlice 2 box_shape (Kidx box_shape (ConstLength i) box_shape_w PHole)).
  (** The place [( *xs)[i]] (the first element of [( *xs)[i..]]); [**b] for a shared reference
      [b] to a box of a trait object. *)
  Notation xs_elem xs i := (PEElem (PESubL (ConstLength 1%nat) (PESubR (ConstLength i)
    (syn_bsize (boxₛ (dynₛ u32ₛ))) (PEUnsize 2 ((PEVal xs) .*{arrayₛ 2 (boxₛ (dynₛ u32ₛ))}))))).
  Notation shr_box_obj b := ((PEVal b) .*{boxₛ (dynₛ u32ₛ)} .*{dynₛ u32ₛ}).

  Definition sum2_f : val :=
    fn: ["xs"] :=
      let: "b0" := Skip;; &ˢ (pe_ptr (xs_elem "xs" 0%nat)) in
      let: "s0" := &ˢ (pe_ptr (shr_box_obj "b0")) in
      letcalldyn: "r0" := "s0" .{0%nat} [] in
      let: "b1" := Skip;; &ˢ (pe_ptr (xs_elem "xs" 1%nat)) in
      let: "s1" := &ˢ (pe_ptr (shr_box_obj "b1")) in
      letcalldyn: "r1" := "s1" .{0%nat} [] in
      let: "r" := BinOp (IntOp IAddUnchecked u32) "r0" "r1" in
      return: ["r"].

  Definition sum2_spec : fn_spec [at_thin_ptrₛ (arrayₛ 2 (boxₛ (dynₛ u32ₛ)))] u32ₛ () :=
    λ _ post _ '-[xs], λ mask π,
      let m0 := dyn_model (𝔐:=u32ₛ) (array_to_list xs.2 !!! 0%nat).2 in
      let m1 := dyn_model (𝔐:=u32ₛ) (array_to_list xs.2 !!! 1%nat).2 in
      int_in_range u32 m0 ∧ int_in_range u32 m1 ∧ int_in_range u32 (m0 + m1) ∧
      post (m0 + m1) mask π.

  Lemma sum2_type :
    typed_val sum2_f ((fn<κ>(∅; &shr{κ} (array_ty 2 box_shape)) → u32t) sum2_spec)
      (sum2_f, ()).
  Proof.
    unfold sum2_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ (arrayₛ 2 (boxₛ (dynₛ u32ₛ)))] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} (array_ty 2 box_shape)]%T u32t%T AtomicClosed) sum2_spec _
      [BNamed "xs"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vxs []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|]. apply tctx_vplace_unfold_shr. }
      (* &xs[0] *)
      tylet (eapply (type_share_proj_instr _ _ _ vxs (PShr κ PHole) κ
          (OfTy (array_ty 2 box_shape)) (OfTy (array_ty 2 box_shape)) [PjConstIndex 0]
          (array_ty 2 box_shape)); [solve_proj_ctx|done|done|by split|simpl; solve_typing..|done]).
      iIntros (vb0). pe_simpl_subst.
      (* &**b0 *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ vb0 κ PHole (OfTy box_shape)
          (OwnPtrLty 0 (OfTy shape_ty))); [done|done|by intros|solve_lty_wf_to]. }
      tylet (eapply (type_share_place_instr _ _ _ vb0 (PShr κ (POwn 0 PHole)) κ
          (OfTy shape_ty) shape_ty (OfTy shape_ty)); [done|by split|simpl; solve_typing..]).
      iIntros (vs0). pe_simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vs0 []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (vr0). pe_simpl_subst.
      (* &xs[1] *)
      tylet (eapply (type_share_proj_instr _ _ _ vxs (PShr κ PHole) κ
          (OfTy (array_ty 2 box_shape)) (OfTy (array_ty 2 box_shape)) [PjConstIndex 1]
          (array_ty 2 box_shape)); [solve_proj_ctx|done|done|by split|simpl; solve_typing..|done]).
      iIntros (vb1). pe_simpl_subst.
      (* &**b1 *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]).
        eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ vb1 κ PHole (OfTy box_shape)
          (OwnPtrLty 0 (OfTy shape_ty))); [done|done|by intros|solve_lty_wf_to]. }
      tylet (eapply (type_share_place_instr _ _ _ vb1 (PShr κ (POwn 0 PHole)) κ
          (OfTy shape_ty) shape_ty (OfTy shape_ty)); [done|by split|simpl; solve_typing..]).
      iIntros (vs1). pe_simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vs1 []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (vr1). pe_simpl_subst.
      tylet (apply (type_add_unchecked_instr u32 vr0 vr1)).
      iIntros (vr). pe_simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_just. }
      { reflexivity. }
    }
    intros post [xs []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /area_spec /sum2_spec /=.
    intros (? & ? & ? & ?). split_and!; done || lia.
  Qed.
End dyn_examples.
