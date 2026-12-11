From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int value_ctx own uniq_bor slice
  place_puniq place_resolve place_read place_write slice_uniq_place tstruct
  place_fat.
From lrust.typing Require Import uniq_util place_res_rslv. From lrust.typing Require Import tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Unique borrows of structs whose last field is a slice, as places

A unique borrow of [S<[i32; 3]>] ([examples/tstruct.v]) is unsized to a unique borrow [s] of [S]
([type_unsize_uniq_gen_instr]), which is the place [s ◁ₗ{α} GStructLty S_head true +[OfTy usize;
SliceLty i32]] of its head field and of the slice place of its tail
([type_uniq_to_vplace_instr], [type_unfold_vplace_tstruct_instr],
[type_uniq_tstruct_tail_to_slice_instr]; [design_docs/layout-meta-and-slices.md] §13). The
tail is split at a runtime index [i] and at [1] at the root of the borrow
([type_vplace_slice_split_path_instr] and the following rules, at the hole of
[PUniq α (GPField S_head true +[_] PHole +[])]). The generic place rules then read
and write [s.len] (the hole of [Klen]), borrow the element [s.data[i]] (the hole of [Kel]) and,
while it is borrowed, read, write and borrow [s.len] again; the place is given up with both holes
borrowed ([tctx_drop_vplace_uniq]) ([len_elem]). In [set_give], [s.data[i]] and [s.len] are
written and [s] is given up with its leaves unblocked: its prophecy is resolved to the current
values of the place ([type_giveup_vplace_uniq_instr]). *)

Section tstruct_uniq_example.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).

  (** [Ks1 vi], [Ks2 vi]: the slice steps of the tail [data]: [data[i..]], and [data[i..i+1]] in
      it. *)
  Notation Ks1 vi := (PConcatR (SliceLty i32t) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty i32t)
    (PConcatL PHole (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).
  (** The element [s.data[i]] (the field [len] is [lh]), and the field [s.len] (the tail is
      [ld]). *)
  Notation Kel α lh vi := (PUniq α (GPField S_head true +[lh] (PConcatR (SliceLty i32t)
    (PConcatL (PElem (0%Z: ~~ i32ₛ) PHole) (SliceLty i32t) (ConstLength 1))
    (VariableLength (of_val vi))) +[])).
  (** The tail [s.data] at the root of the borrow. *)
  Notation Ktl α := (PUniq α (GPField S_head true +[OfTy usizet] (PHole (𝔅:=sliceₛ i32ₛ)) +[])).
  Notation Klen α ld := (PUniq α (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[ld])).
  Notation Dsplit lel vi := (ConcatLty (SliceLty i32t)
    (ConcatLty (ArrayLty 1 lel) (SliceLty i32t) (ConstLength 1)) (VariableLength (of_val vi))).

  Lemma Klen_vexpr α (ld: lty (sliceₛ i32ₛ)) (vs: val) :
    pctx_vexpr (Klen α ld) vs = BinOp OffsetOp (Proj 0 vs) (MLit (VInt (Z.of_nat S_len_off))).
  Proof. by rewrite /= S_goffs_len. Qed.
  Lemma Kel_vexpr α (lh: lty (intₛ usize)) (vs vi: val) :
    pctx_vexpr (Kel α lh vi) vs = BinOp OffsetOp (BinOp OffsetOp (Proj 0 vs)
      (MLit (VInt (Z.of_nat S_data_off)))) (BinOp MultOp vi (MLit (VInt (Z.of_nat (syn_bsize i32ₛ))))).
  Proof. by rewrite /= S_goffs_data eval_path_of_val. Qed.

  (*
  ```
  fn len_elem<'a>(a: &'a mut S<[i32; 3]>, i: usize, v: usize)
      -> (usize, usize, &'a mut usize, &'a mut i32) {
    let s: &mut S = a;
    let n = s.len;            // a head field
    let e = &mut s.data[i];   // an element of the tail, at a runtime index
    s.len = v;                // the head field, written while the element is borrowed
    let m = s.len;            // and read again
    let h = &mut s.len;       // and borrowed: two sibling borrows of s
    (n, m, h, e)
  }
  ```
  *)
  Definition len_elem : expr := (
    let: "s" := MkTuple ["a"; MLit (VInt 3)] in                (* a as &mut S *)
    Skip;; Seq Skip Skip;; Seq Skip Skip;;                      (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;             (* data split at i and 1 *)
    let: "n" := !ᶜ{MInt usize} (tstruct_field "s" S_len_off) in
    let: "e" := &ᵘ (tstruct_elem "s" S_data_off "i" (syn_bsize i32ₛ)) in
    tstruct_field "s" S_len_off <-{MInt usize} "v";;
    let: "m" := !ᶜ{MInt usize} (tstruct_field "s" S_len_off) in
    let: "h" := &ᵘ (tstruct_field "s" S_len_off) in
    jump: "return" ["n"; "m"; "h"; "e"])%E.

  (** The final value of the old borrow of [type_unsize_uniq_gen_instr] (at [unsize_tail_uniq]
      of [unsize_array_uniq]) in terms of that of the new one: the same head field, and the
      tail as a list is the final slice. *)
  Local Lemma plast_map_pair {A} {F: A → Type} {X Y Y'} (f: F Y → F Y')
      (a: plist F ([X] ++ [Y])) (b: plist F ([X] ++ [Y'])) :
    plast_map f a = b → phd a = phd b ∧ f (plast a) = plast b.
  Proof. destruct a as [a0 [a1 []]]. by intros <-. Qed.

  Lemma uniq_bor_future_set_current {𝔄} (b: ~~(uniq_borₛ 𝔄)) c π :
    uniq_bor_future (uniq_bor_set_current b c) π = uniq_bor_future b π.
  Proof. destruct b as [[[[[??]?]?]?]?]. rewrite /uniq_bor_future /=. apply uniq_prvar_app_irrel. Qed.

  Definition ret_nmhe : predl_trans' [intₛ usize; intₛ usize; uniq_borₛ (intₛ usize); uniq_borₛ i32ₛ]
      (Π! [intₛ usize; intₛ usize; uniq_borₛ (intₛ usize); uniq_borₛ i32ₛ]) :=
    λ post '-[n; m; h; e], post -[n; m; h; e].

  Lemma len_elem_type ϝ α (k va vi vv: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 4, +[vhd v ◁ᵥ usizet; vhd (vtl v) ◁ᵥ usizet;
            vhd (vtl (vtl v)) ◁ᵥ &uniq{α} usizet; vhd (vtl (vtl (vtl v))) ◁ᵥ &uniq{α} i32t] } ret_nmhe]
        +[va ◁ᵥ &uniq{α} S3_ty; vi ◁ᵥ usizet; vv ◁ᵥ usizet]
        (subst "return" k (subst "a" va (subst "i" vi (subst "v" vv len_elem))))
        (λ post '-[a; i; v], λ mask π,
          let xs := uniq_bor_current a in
          ((Z.to_nat i < 3)%nat ∧
          ∀ (h: ~~(uniq_borₛ (intₛ usize))) (e: ~~(uniq_borₛ i32ₛ)),
            uniq_bor_current h = v →
            uniq_bor_current e = array_to_list (plast xs) !!! Z.to_nat i →
            phd (uniq_bor_future a π : plist proph_interp_of_syn_type [intₛ usize; arrayₛ 3 i32ₛ]) =
              uniq_bor_future h π →
            parray_to_list (plast (F:=proph_interp_of_syn_type) (Xl:=[intₛ usize])
                (X:=arrayₛ 3 i32ₛ) (uniq_bor_future a π)) =
              <[Z.to_nat i := uniq_bor_future e π]> (array_to_list (plast xs) : list Z) →
            post -[phd xs; v; h; e] mask π)%type).
  Proof.
    rewrite /len_elem /tstruct_field /tstruct_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &mut S *)
      tyapply type_let.
      { apply (type_unsize_uniq_gen_instr α S3_ty S_ty 3 _ _ _ _ _ (UnsizeUniq0:=unsize_tail_uniq S_head
          +[usizet] (array_ty 3 i32t) (slice_ty i32t) 3 _ _ _ _ (unsize_array_uniq 3 i32t)));
          [solve_typing|].
        apply lctx_lft_incl_static. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      (* s as a place; its tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ s α S_ty). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_tstruct_instr _ _ _ s S_head (PUniq α PHole) +[usizet] i32t);
          [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_uniq_tstruct_tail_to_slice_instr _ _ _ s S_head (PUniq α PHole) +[OfTy usizet] i32t);
          [by eexists|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ s (Ktl α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ s (Ktl α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ s (Ktl α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* let n = s.len *)
      tyapply type_let.
      { rewrite -(Klen_vexpr α (Dsplit (OfTy i32t) vi)).
        apply (type_read_place_instr _ _ _ s (Klen α (Dsplit (OfTy i32t) vi)) (OfTy usizet) usizet static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vn). simpl_subst.
      (* let e = &mut s.data[i] *)
      tyapply type_let.
      { rewrite -(Kel_vexpr α (OfTy usizet)).
        apply (type_borrow_place_instr _ _ _ s (Kel α (OfTy usizet) vi) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (ve). simpl_subst.
      (* s.len = v, while the element is borrowed *)
      tyapply type_seq.
      { rewrite -(Klen_vexpr α (Dsplit (UniqBlocked i32t α) vi)).
        eapply (type_write_place_instr _ _ _ s vv (Klen α (Dsplit (UniqBlocked i32t α) vi)) (OfTy usizet) usizet);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* let m = s.len *)
      tyapply type_let.
      { rewrite -(Klen_vexpr α (Dsplit (UniqBlocked i32t α) vi)).
        apply (type_read_place_instr _ _ _ s (Klen α (Dsplit (UniqBlocked i32t α) vi)) (OfTy usizet) usizet static);
          [by constructor|apply _|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vm). simpl_subst.
      (* let h = &mut s.len *)
      tyapply type_let.
      { rewrite -(Klen_vexpr α (Dsplit (UniqBlocked i32t α) vi)).
        apply (type_borrow_place_instr _ _ _ s (Klen α (Dsplit (UniqBlocked i32t α) vi)) α usizet);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (vh). simpl_subst.
      (* give up s with both holes borrowed *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). eapply (tctx_incl_frame_r +[_] +[] +[_; _; _]).
        apply tctx_drop_vplace_uniq; [solve_typing|done|]. simpl. split_and!; try done; by intros ???. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a [i [v []]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_nmhe /=. intros [Hi Hspec].
    destruct a as [[[[[l xs] ξi] d] g] idx]. destruct xs as [n0 [ys []]].
    destruct ys as [y0 [y1 [y2 []]]]. simpl in *.
    intros b Hb Hfb. rewrite Hb /=.
    destruct (plast_map_pair (F:=proph_interp_of_syn_type) (X:=intₛ usize) (Y:=arrayₛ 3 i32ₛ)
      (Y':=sliceₛ i32ₛ) _ _ _ Hfb) as [Hh Ht].
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (Z.to_nat i) as [|[|[|j]]]; [| | |lia]; simpl;
      (split; [lia|]); (split; [done|]); intros m1 Hm1 _ fb _ m0 Hm0 Hfin;
      destruct m0 as [[[[[l0 c0] ζ0] d0] g0] i0]; simpl in Hm0; subst c0;
      destruct m1 as [[[[[l1 c1] ζ1] d1] g1] i1]; simpl in Hm1; subst c1;
      rewrite !uniq_bor_future_set_current in Hfin;
      destruct b as [[[[[lb cb] ξb] db] gb] ib]; simpl in Hb, Hfin; subst cb;
      apply Hspec; try done;
      first [rewrite Hh Hfin /uniq_bor_future /=; reflexivity|rewrite Ht Hfin /=; reflexivity].
  Qed.
  (*
  ```
  fn set_give<'a>(a: &'a mut S<[i32; 3]>, i: usize, v: i32, m: usize) {
    let s: &mut S = a;
    s.data[i] = v;            // an element of the tail, at a runtime index
    s.len = m;                // the head field
  }                           // s is given up with its leaves unblocked (resolved)
  ```
  *)
  Definition set_give : expr := (
    let: "s" := MkTuple ["a"; MLit (VInt 3)] in                (* a as &mut S *)
    Skip;; Seq Skip Skip;; Seq Skip Skip;;                      (* s as a place *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;             (* data split at i and 1 *)
    tstruct_elem "s" S_data_off "i" (syn_bsize i32ₛ) <-{MInt i32} "v";;
    tstruct_field "s" S_len_off <-{MInt usize} "m";;
    (Skip;; #☠);;                                               (* s given up *)
    jump: "return" [])%E.

  Definition ret_none : predl_trans' [] (Π! []) := λ post '-[], post -[].

  Lemma set_give_type ϝ α (k va vi vv vm: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[va ◁ᵥ &uniq{α} S3_ty; vi ◁ᵥ usizet; vv ◁ᵥ i32t; vm ◁ᵥ usizet]
        (subst "return" k (subst "a" va (subst "i" vi (subst "v" vv (subst "m" vm set_give)))))
        (λ post '-[a; i; v; m], λ mask π,
          let xs := uniq_bor_current a in
          ((Z.to_nat i < 3)%nat ∧
          (phd (uniq_bor_future a π : plist proph_interp_of_syn_type [intₛ usize; arrayₛ 3 i32ₛ]) =
              m →
            parray_to_list (plast (F:=proph_interp_of_syn_type) (Xl:=[intₛ usize])
                (X:=arrayₛ 3 i32ₛ) (uniq_bor_future a π)) =
              <[Z.to_nat i := v]> (array_to_list (plast xs) : list Z) →
            post -[] mask π))%type).
  Proof.
    rewrite /set_give /tstruct_field /tstruct_elem. simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &mut S *)
      tyapply type_let.
      { apply (type_unsize_uniq_gen_instr α S3_ty S_ty 3 _ _ _ _ _ (UnsizeUniq0:=unsize_tail_uniq S_head
          +[usizet] (array_ty 3 i32t) (slice_ty i32t) 3 _ _ _ _ (unsize_array_uniq 3 i32t)));
          [solve_typing|].
        apply lctx_lft_incl_static. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      (* s as a place; its tail split at i and 1 *)
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ s α S_ty). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_tstruct_instr _ _ _ s S_head (PUniq α PHole) +[usizet] i32t);
          [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_uniq_tstruct_tail_to_slice_instr _ _ _ s S_head (PUniq α PHole) +[OfTy usizet] i32t);
          [by eexists|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_path_instr _ _ _ s (Ktl α) PHole i32t vi);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_split_const_instr _ _ _ s (Ktl α) (Ks1 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_vplace_slice_subslice_to_array_instr _ _ _ s (Ktl α) (Ks2 vi) i32t 1);
          [done|done|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.data[i] = v *)
      tyapply type_seq.
      { rewrite -(Kel_vexpr α (OfTy usizet)).
        eapply (type_write_place_instr _ _ _ s vv (Kel α (OfTy usizet) vi) (OfTy i32t) i32t);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* s.len = m *)
      tyapply type_seq.
      { rewrite -(Klen_vexpr α (Dsplit (OfTy i32t) vi)).
        eapply (type_write_place_instr _ _ _ s vm (Klen α (Dsplit (OfTy i32t) vi)) (OfTy usizet) usizet);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* give up s: its prophecy is resolved to the current values of its leaves *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ s α
          (GStructLty S_head true +[OfTy usizet; Dsplit (OfTy i32t) vi])); [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a [i [v [m []]]]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_none /=. intros [Hi Hspec].
    destruct a as [[[[[l xs] ξi] d] g] idx]. destruct xs as [n0 [ys []]].
    destruct ys as [y0 [y1 [y2 []]]]. simpl in *.
    intros b Hb Hfb. rewrite Hb /=.
    destruct (plast_map_pair (F:=proph_interp_of_syn_type) (X:=intₛ usize) (Y:=arrayₛ 3 i32ₛ)
      (Y':=sliceₛ i32ₛ) _ _ _ Hfb) as [Hh Ht].
    split; [lia|]. intros Hk. rewrite Hk.
    destruct (Z.to_nat i) as [|[|[|j]]] eqn:Hi'; [| | |lia]; simpl;
      (split; [lia|]); (split; [done|]); intros _ _ _ _ _ _ Hfin;
      rewrite !uniq_bor_future_set_current in Hfin;
      destruct b as [[[[[lb cb] ξb] db] gb] ib]; simpl in Hb, Hfin; subst cb;
      apply Hspec;
      first [rewrite Hh Hfin /=; reflexivity|rewrite Ht Hfin /=; reflexivity].
  Qed.
  (*
  ```
  fn set_len_give<'a>(a: &'a mut S<[i32; 3]>, m: usize) {
    let s: &mut S = a;
    s.len = m;                // the head field; the tail stays a leaf of [[i32]]
  }                           // s is given up, unfolded into its fields
  ```
  *)
  Definition set_len_give : expr := (
    let: "s" := MkTuple ["a"; MLit (VInt 3)] in                (* a as &mut S *)
    Skip;; Seq Skip Skip;;                                      (* s as a place, its fields *)
    tstruct_field "s" S_len_off <-{MInt usize} "m";;
    (Skip;; #☠);;                                               (* s given up *)
    jump: "return" [])%E.

  Lemma set_len_give_type ϝ α (k va vm: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 0, +[] } ret_none]
        +[va ◁ᵥ &uniq{α} S3_ty; vm ◁ᵥ usizet]
        (subst "return" k (subst "a" va (subst "m" vm set_len_give)))
        (λ post '-[a; m], λ mask π, post -[] mask π).
  Proof.
    rewrite /set_len_give /tstruct_field. simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (type_unsize_uniq_gen_instr α S3_ty S_ty 3 _ _ _ _ _ (UnsizeUniq0:=unsize_tail_uniq S_head
          +[usizet] (array_ty 3 i32t) (slice_ty i32t) 3 _ _ _ _ (unsize_array_uniq 3 i32t)));
          [solve_typing|].
        apply lctx_lft_incl_static. }
      { solve_typing. } { reflexivity. }
      iIntros (s). simpl_subst.
      tyapply type_seq.
      { apply (type_uniq_to_vplace_instr _ _ _ s α S_ty). }
      { solve_typing. } { reflexivity. }
      tyapply type_seq.
      { apply (type_unfold_vplace_tstruct_instr _ _ _ s S_head (PUniq α PHole) +[usizet] i32t);
          [by eexists|solve_typing]. }
      { solve_typing. } { reflexivity. }
      (* s.len = m *)
      tyapply type_seq.
      { rewrite -(Klen_vexpr α (OfTy (slice_ty i32t))).
        eapply (type_write_place_instr _ _ _ s vm (Klen α (OfTy (slice_ty i32t))) (OfTy usizet) usizet);
          [by apply pctx_wty_same|apply resolve_just|solve_typing]. }
      { solve_typing. } { simpl. reflexivity. }
      (* give up s: a struct with its tail a leaf of an unsized type *)
      tyapply type_seq.
      { apply (type_giveup_vplace_uniq_instr _ _ _ s α
          (GStructLty S_head true +[OfTy usizet; OfTy (slice_ty i32t)])); [solve_typing|solve_typing|done]. }
      { solve_typing. } { reflexivity. }
      tyexact type_jump.
      { rewrite elem_of_list_singleton. reflexivity. }
      { solve_typing. }
      { solve_typing. }
      { reflexivity. }
    }
    intros post [a [m []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_none /=. intros Hp. intros. done.
  Qed.
End tstruct_uniq_example.
