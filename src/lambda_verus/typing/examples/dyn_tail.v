From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type programs cont int unit value_ctx minirust_ops function fn_ptr
  own shr_bor place_read place_pshr vplace dyn dyn_rules unsize_dyn.
From lrust.typing Require Import place_own place_fat place_share place_share_comp place_resolve place_puniq place_proj_base
  tstruct tyapply.
From lrust.typing.examples Require Import dyn.
From lrust.lang Require Import lang notation new_delete.
Set Default Proof Using "Type".
Open Scope Z_scope.

(** * Structs with a trait-object tail ([design_docs/dyn-tails-handover.md])

```
trait Shape { fn area(&self) -> u32; }            // as in [examples/dyn.v]; impl for u32: a square
struct S<T: ?Sized> { x: u32, y: T }
fn s_area(s: &S<dyn Shape>) -> u32 { s.y.area() }
fn make(s: &S<u32>) -> u32 { let d: &S<dyn Shape> = s; s_area(d) }
fn boxed(b: Box<S<u32>>) { let d: Box<S<dyn Shape>> = b; drop(d) }
struct T<U: ?Sized> { b: Box<i32>, z: U }
struct S2<U: ?Sized> { x: u32, y: T<U> }
fn boxed2(b: Box<S2<u32>>) -> Box<S2<dyn Shape>> { b }
fn drop2(d: Box<S2<dyn Shape>>) { drop(d) }
```
The tail [y] of [S<dyn Shape>] is at the offset of the end of the head rounded up to the
alignment in the vtable ([PETail], MiniRust's [tail_offset] of [compute_align] of the metadata).
[s_area] views the referent of [s] as the struct place of its fields
([tctx_change_vplace_shr]), shares the tail ([type_share_place_instr] at [Ky]: the program
[y_pl], the address computed from the vtable) and calls the method through the new reference
([type_letcall_dyn_shr]). [s_size_type]: [size_of_val(s)] ([type_size_of_val_shr_instr]), the
size of the struct at the concrete type of its tail ([S_vsize_unsize]: 8 for [S<u32>]).
[make] allocates the vtable of the impl and unsizes the reference ([type_unsize_dyn_gen_shr_instr]
at [unsize_dyn_tail] of [unsize_dyn_base]); the result is [y * y]. [boxed] unsizes a box
([type_unsize_dyn_gen_own_instr]) and frees it as an owned place of an unsized type
([type_drop_oplace_fat_instr]: the size and the alignment of the block from the metadata).
[boxed2]: a nested trait-object tail ([unsize_dyn_tail] twice); [drop2_type]: its drop frees the
inner box [d.y.b] ([tctx_unfold_oplace_tstruct_vtable], [field_addr_expr] at the offset of [y]
from the vtable) and then the block of [d]. *)

Section dyn_tail.
  Context `{!typeG Σ}.

  Notation u32t := (int_ty u32).
  Notation u32ₛ := (intₛ u32).
  Notation shape_ty := (dyn_ty shape_tr static mk0).

  Definition S_head : struct_layout := c_hlayout [MInt u32].
  Notation Sₛ := (tstructₛ S_head ([u32ₛ] ++ [dynₛ u32ₛ])).
  Notation S_ty := (tstruct_ty S_head (+[u32t] h++ +[shape_ty])).
  Notation Su_ty := (tstruct_ty S_head (+[u32t] h++ +[u32t])).

  Notation SpS := (GStructLty S_head true +[OfTy u32t; OfTy shape_ty]).
  Notation Ky κ := (PShr κ (GPField S_head true +[OfTy u32t] (PHole (𝔅:=dynₛ u32ₛ)) +[])).
  Notation y_pl s := (PETail (sl_size (struct_hlay S_head [MInt u32])) LSDyn ((PEVal s) .*{Sₛ})).

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Definition T_head : struct_layout := c_hlayout [syn_mty (boxₛ i32ₛ)].
  Notation Tₛ := (tstructₛ T_head ([boxₛ i32ₛ] ++ [dynₛ u32ₛ])).
  Notation T_ty := (tstruct_ty T_head (+[own_ty 4 i32t] h++ +[shape_ty])).
  Notation Tu_ty := (tstruct_ty T_head (+[own_ty 4 i32t] h++ +[u32t])).
  Notation S2ₛ := (tstructₛ S_head ([u32ₛ] ++ [Tₛ])).
  Notation S2_ty := (tstruct_ty S_head (+[u32t] h++ +[T_ty])).
  Notation S2u_ty := (tstruct_ty S_head (+[u32t] h++ +[Tu_ty])).

  (** The layout strategy of [S<dyn Shape>] ([LSTail] of the head and [LSDyn]), not unfolded by
      [simpl]. *)
  Definition S_ls : lay_strategy := lm_strategy (syn_meta Sₛ).
  Arguments S_ls : simpl never.
  Definition S_box_pt : ptr_type := syn_ptr_type (boxₛ Sₛ).
  Arguments S_box_pt : simpl never.
  Definition S2u_size : nat := ty_bsize S2u_ty.
  Arguments S2u_size : simpl never.
  Definition S2_box_pt : ptr_type := syn_ptr_type (boxₛ S2ₛ).
  Arguments S2_box_pt : simpl never.

  Lemma Ky_vptr κ (vs: val) : pctx_vptr (Ky κ) vs = pe_ptr (y_pl vs).
  Proof. reflexivity. Qed.

  Definition s_area_f : val :=
    fn: ["s"] :=
      let: "t" := &ˢ (pe_ptr (y_pl "s")) in
      letcalldyn: "r" := "t" .{0%nat} [] in
      return: ["r"].

  Definition s_area_spec : fn_spec [at_thin_ptrₛ Sₛ] u32ₛ () :=
    λ _ post _ '-[s], λ mask π, int_in_range u32 (dyn_model (𝔐:=u32ₛ) (plast s.2)) ∧
      post (dyn_model (𝔐:=u32ₛ) (plast s.2)) mask π.

  Lemma s_area_type :
    typed_val s_area_f ((fn<κ>(∅; &shr{κ} S_ty) → u32t) s_area_spec) (s_area_f, ()).
  Proof.
    unfold s_area_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ Sₛ] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} S_ty]%T u32t%T AtomicClosed) s_area_spec _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ _ κ PHole (OfTy S_ty) SpS); [done|done|by intros|solve_lty_wf_to]. }
      tyapply type_let.
      { rewrite -(Ky_vptr κ). eapply (type_share_place_instr _ _ _ vs (Ky κ) κ (OfTy shape_ty) shape_ty);
          [done|by split|solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vtable). pe_simpl_subst.
      iApply (type_letcall_dyn_shr shape_tr static mk0 0 [] u32ₛ (λ _, +[]) (λ _, u32t) area_spec κ vtable []);
        [done|solve_typing|apply lctx_ictx_alive_nil; solve_typing|intros; solve_typing|solve_typing|].
      iIntros (vr). pe_simpl_subst.
      tyapply typed_body_tctx_incl. { eapply tctx_incl_tail. apply tctx_drop_vplace_shr. }
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [[l [x0 [y []]]] []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /area_spec /s_area_spec /=. done.
  Qed.

  (** [size_of_val(s)] for [s: &S<dyn Shape>]: the size of the value, at its metadata. *)
  Lemma s_size_type ϝ κ I (vs: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] I +[vs ◁ᵥ &shr{κ} S_ty]
      (UnOp (SizeOfOp (lm_strategy (syn_meta Sₛ))) (UnOp MetaOp vs))
      (λ v, +[vs ◁ᵥ &shr{κ} S_ty; v ◁ᵥ int_ty usize])
      (λ post '-[s], post -[s; Z.of_nat (ty_vsize S_ty s.2)]).
  Proof. apply (type_size_of_val_shr_instr S_ty). cbn [syn_kind]. by rewrite fmap_app /=. Qed.

  (** The value of [S<u32>] unsized to [S<dyn Shape>] has the size of [S<u32>]. *)
  Lemma S_vsize_unsize vtable dd (x: ~~(tstructₛ S_head ([u32ₛ] ++ [u32ₛ]))) :
    ty_vsize S_ty (plast_map (dyn_of u32t sq_vw vtable dd) x) = 8%nat.
  Proof.
    rewrite (unsize_dyn_vsize shape_tr static mk0 u32t sq_vw Su_ty S_ty (λ vtable dd, plast_map (dyn_of u32t sq_vw vtable dd))).
    rewrite /ty_bsize -ty_mty_eq. by vm_compute.
  Qed.

  (** [&ᶠ] of the function of a method. *)
  Local Lemma type_impl_fn_alloc_instr {𝔐} (ms: method_sig 𝔐) (ty: type u32ₛ) vw p E L I :
    typed_instr E L I +[p ◁ᶠ impl_fn ms ty vw] (FnAlloc p)
      (λ v, +[v ◁ᵥ fn_ptr_ty (impl_fn ms ty vw); p ◁ᶠ impl_fn ms ty vw])
      (λ post '-[fx], λ mask π, ∀ l, post -[(l, fx); fx] mask π).
  Proof. apply type_fn_alloc_instr. Qed.

  (*
  ```
  fn make(s: &S<u32>) -> u32 { let d: &S<dyn Shape> = s; s_area(d) }   // impl Shape for u32 (a square)
  ```
  The vtable of the impl is allocated ([type_vtable_alloc_instr]); the reference is unsized to
  [&S<dyn Shape>] ([type_unsize_dyn_gen_shr_instr] at [unsize_dyn_tail] of [unsize_dyn_base]).
  *)
  Definition make_f : val :=
    fn: ["s"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ Sₛ))) "s" "vs" in
      let: "a" := s_area_f in
      letcall: "r" := "a" ["d"] in
      return: ["r"].

  Definition make_spec : fn_spec [at_thin_ptrₛ (tstructₛ S_head ([u32ₛ] ++ [u32ₛ]))] u32ₛ () :=
    λ _ post _ '-[s], λ mask π, int_in_range u32 (plast s.2 * plast s.2) ∧
      post (plast s.2 * plast s.2) mask π.

  Lemma make_type :
    typed_val make_f ((fn<κ>(∅; &shr{κ} Su_ty) → u32t) make_spec) (make_f, ()).
  Proof.
    unfold make_f. unlock.
    opose proof (@type_fn _ _ _ [at_thin_ptrₛ (tstructₛ S_head ([u32ₛ] ++ [u32ₛ]))] u32ₛ () false ()
      (λ κ, FP ∅ +[&shr{κ} Su_ty]%T u32t%T AtomicClosed) make_spec _ [BNamed "s"] _ _ _) as H.
    unlock in H. apply H. clear H.
    intros κ ϝ k ku wl. destruct wl as [vs []]. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let. { apply sq_area_type. } { solve_typing. } { reflexivity. }
      iIntros (vfs). pe_simpl_subst.
      tylet (apply (type_impl_fn_alloc_instr area_sig u32t sq_vw vfs)).
      iIntros (vps). pe_simpl_subst.
      tyapply type_let. { apply (type_vtable_alloc_instr shape_tr u32t sq_vw [vps: expr]); apply _. }
      { solve_typing. } { reflexivity. }
      iIntros (vvs). pe_simpl_subst.
      tylet (apply (type_unsize_dyn_gen_shr_instr shape_tr static mk0 u32t sq_vw Su_ty S_ty
        (λ vtable dd, plast_map (dyn_of u32t sq_vw vtable dd)) κ vs vvs);
        [solve_typing|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vd). pe_simpl_subst.
      tyapply type_let. { apply s_area_type. } { solve_typing. } { reflexivity. }
      iIntros (va). pe_simpl_subst.
      iApply (type_letcall κ (λ κ, FP ∅ +[&shr{κ} S_ty]%T u32t%T AtomicClosed)
        s_area_spec va [vd: expr]).
      { solve_typing. } { apply lctx_ictx_alive_nil. solve_typing. }
      { solve_typing. } { solve_typing. }
      iIntros (vr). pe_simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_cons_just, resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [[l [x0 [y []]]] []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /make_spec /s_area_spec /=.
    auto.
  Qed.

  (*
  ```
  fn boxed(b: Box<S<u32>>) { let d: Box<S<dyn Shape>> = b; drop(d) }
  ```
  The box is unsized ([type_unsize_dyn_gen_own_instr]) and freed as an owned place of an
  unsized type ([type_drop_oplace_fat_instr]: the size and the alignment of its block are
  computed from its metadata, the size and the alignment of the vtable through the layout of the
  struct, [LSTail]).
  *)
  Definition boxed_f : val :=
    fn: ["b"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := BinOp (ConstructWideOp S_box_pt) "b" "vs" in
      (#☠;;
       delete [UnOp (SizeOfOp S_ls) (UnOp MetaOp "d"); UnOp (AlignOfOp S_ls) (UnOp MetaOp "d");
         UnOp ThinPtrOp "d"]);;
      let: "r" := MkTuple [] in
      return: ["r"].

  Definition boxed_spec : fn_spec [boxₛ (tstructₛ S_head ([u32ₛ] ++ [u32ₛ]))] unitₛ () :=
    λ _ post _ _, λ mask π, post () mask π.

  Lemma boxed_type :
    typed_val boxed_f ((fn(∅; own_ty 8 Su_ty) → unit_ty) boxed_spec) (boxed_f, ()).
  Proof.
    unfold boxed_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ (tstructₛ S_head ([u32ₛ] ++ [u32ₛ]))] unitₛ () false ()
      (λ _: (), FP ∅ +[own_ty 8 Su_ty]%T unit_ty%T AtomicClosed) boxed_spec _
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
      tylet (apply (type_unsize_dyn_gen_own_instr shape_tr static mk0 u32t sq_vw Su_ty S_ty
        (λ vtable dd, plast_map (dyn_of u32t sq_vw vtable dd)) 8 vb vvs);
        [rewrite /ty_bsize -ty_mty_eq; by vm_compute|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vd). pe_simpl_subst.
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_] +[_]).
        apply (tctx_own_to_oplace_gen _ _ vd 0 S_ty). right. cbn [syn_kind]. by rewrite fmap_app. }
      (* The program of the drop of the place, in the form of the rule. *)
      rewrite (_ : UnOp ThinPtrOp vd = shr_root_expr Sₛ vd); [|done].
      rewrite (_ : UnOp (SizeOfOp S_ls) (UnOp MetaOp vd) = root_size_expr Sₛ vd); [|done].
      rewrite (_ : UnOp (AlignOfOp S_ls) (UnOp MetaOp vd) = root_align_expr Sₛ vd); [|done].
      rewrite (_ : (#☠ ;; delete [root_size_expr Sₛ vd; root_align_expr Sₛ vd; shr_root_expr Sₛ vd])%E =
        (drop_boxes (OfTy S_ty) (shr_root_expr Sₛ vd) (UnOp MetaOp vd) ;;
          delete [root_size_expr Sₛ vd; root_align_expr Sₛ vd; shr_root_expr Sₛ vd])%E); [|done].
      tyapply type_seq.
      { apply (type_drop_oplace_fat_instr _ _ _ vd 0 (OfTy S_ty) (const (const True)));
          [cbn [syn_kind]; by rewrite fmap_app|done|apply lty_resolve_ofty, resolve_just]. }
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
  struct T<U: ?Sized> { b: Box<i32>, z: U }
  struct S2<U: ?Sized> { x: u32, y: T<U> }
  fn boxed2(b: Box<S2<u32>>) -> Box<S2<dyn Shape>> { b }
  fn drop2(d: Box<S2<dyn Shape>>) { drop(d) }
  ```
  A nested trait-object tail: [S2<u32>] unsizes to [S2<dyn Shape>] through the tail [T<u32>]
  ([unsize_dyn_tail] twice, then [unsize_dyn_base]); the offset of [y] depends on the alignment
  in the vtable. [drop2_type]: the drop of [d] frees the box [d.y.b] and then the block of [d].
  *)
  Definition boxed2_f : val :=
    fn: ["b"] :=
      let: "fs" := sq_area_f in
      let: "ps" := &ᶠ "fs" in
      let: "vs" := VtableAlloc (ty_bsize u32t) (ty_align u32t) (MkTuple ["ps"]) in
      let: "d" := BinOp (ConstructWideOp S2_box_pt) "b" "vs" in
      return: ["d"].

  Definition boxed2_spec : fn_spec [boxₛ (tstructₛ S_head ([u32ₛ] ++ [tstructₛ T_head ([boxₛ i32ₛ] ++ [u32ₛ])]))]
    (boxₛ S2ₛ) () := λ _ post _ _, λ mask π, ∀ d, post d mask π.

  Lemma boxed2_type :
    typed_val boxed2_f ((fn(∅; own_ty S2u_size S2u_ty) → own_ty 0 S2_ty) boxed2_spec) (boxed2_f, ()).
  Proof.
    unfold boxed2_f. unlock.
    opose proof (@type_fn _ _ _ [boxₛ (tstructₛ S_head ([u32ₛ] ++ [tstructₛ T_head ([boxₛ i32ₛ] ++ [u32ₛ])]))]
      (boxₛ S2ₛ) () false () (λ _: (), FP ∅ +[own_ty S2u_size S2u_ty]%T (own_ty 0 S2_ty)%T AtomicClosed)
      boxed2_spec _ [BNamed "b"] _ _ _) as H.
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
      tylet (apply (type_unsize_dyn_gen_own_instr shape_tr static mk0 u32t sq_vw S2u_ty S2_ty
        (λ vtable dd, plast_map (F:=~~) (Xl:=[u32ₛ]) (X:=tstructₛ T_head ([boxₛ i32ₛ] ++ [u32ₛ])) (Y:=Tₛ)
          (plast_map (F:=~~) (Xl:=[boxₛ i32ₛ]) (X:=u32ₛ) (Y:=dynₛ u32ₛ) (dyn_of u32t sq_vw vtable dd))) S2u_size vb vvs);
        [done|solve_typing|solve_typing|done|done|intros _; by apply view_proph_inj_noproph]).
      iIntros (vd). pe_simpl_subst.
      tyexact type_jump.
      { apply fn_cctx_ret. }
      { solve_typing. }
      { apply resolve_tctx_cons_just, resolve_tctx_nil. }
      { reflexivity. }
    }
    intros post [b []] mask π. simpl.
    rewrite /fn_spec_opt /trans_upper /trans_tail /tr_ret /boxed2_spec /=. auto.
  Qed.

  (** The place of [S2<dyn Shape>] with its fields unfolded: the tail [y] as the place of its
      fields, with the box [y.b] unfolded. *)
  Notation lt2 := (GStructLty S_head true +[OfTy u32t;
    GStructLty T_head true +[OwnPtrLty 4 (OfTy i32t); OfTy shape_ty]]).

  (** The resolution of the fields of [lt2]: nothing to resolve. *)
  Local Definition rs_T : plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) [boxₛ i32ₛ; dynₛ u32ₛ] :=
    (λ _ _, True) -:: (λ _ _, True) -:: -[].
  Local Definition rs_S2 : plist (λ 𝔄, ~~𝔄 → proph_asn → Prop) [u32ₛ; tstructₛ T_head [boxₛ i32ₛ; dynₛ u32ₛ]] :=
    (λ _ _, True) -:: fields_rslv_pred rs_T -:: -[].

  (** [drop(d)] for [d: Box<S2<dyn Shape>>]: [d] is viewed as the place of its fields, [d.y] as
      the place of its fields ([tctx_unfold_oplace_tstruct_vtable], twice) and [d.y.b] unfolded
      ([tctx_unfold_oplace_own]); the place is dropped ([type_drop_oplace_fat_instr]): the box
      [d.y.b] is freed, at the address of [y] computed from the alignment in the vtable
      ([field_addr_expr]), then the block of [d], of the size and the alignment of its value. *)
  Lemma drop2_type E L I (vd: val) :
    typed_instr E L I +[vd ◁ᵥ own_ty 0 S2_ty]
      (drop_boxes lt2 (shr_root_expr S2ₛ vd) (UnOp MetaOp vd);;
        delete [root_size_expr S2ₛ vd; root_align_expr S2ₛ vd; shr_root_expr S2ₛ vd])%E
      (λ _, +[]) (λ post _, post -[]).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_incl_l.
      { eapply tctx_incl_trans.
        { apply (tctx_own_to_oplace_gen _ _ vd 0 S2_ty). right. cbn [syn_kind]. by rewrite !fmap_app. }
        eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct_vtable _ _ _ _ S_head PHole +[u32t] T_ty)|].
        eapply tctx_incl_trans; [by apply (tctx_unfold_oplace_tstruct_vtable _ _ _ _ T_head
          (GPField S_head true +[OfTy u32t] PHole +[]) +[own_ty 4 i32t] shape_ty)|].
        apply (tctx_unfold_oplace_own _ _ _ _ (GPField S_head true +[OfTy u32t]
          (GPField T_head true +[] PHole +[OfTy shape_ty]) +[]) 4 i32t); [by left|done]. }
      apply (type_drop_oplace_fat_instr _ _ _ vd 0 lt2 (fields_rslv_pred rs_S2)); [by cbn|done|].
      apply lty_resolve_struct. constructor; [|constructor; [|constructor]].
      - apply lty_resolve_ofty, resolve_just.
      - apply lty_resolve_struct. constructor; [|constructor; [|constructor]].
        + refine (lty_resolve_own _ _ _ _ (λ _ _, True) _). apply lty_resolve_ofty, resolve_just.
        + apply lty_resolve_ofty, resolve_just. }
    intros post [b []] mask π Hp _. done.
  Qed.
End dyn_tail.
