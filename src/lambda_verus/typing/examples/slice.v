From iris.proofmode Require Import proofmode.
From lrust.typing Require Import unsize unsize_uniq.
From lrust.typing Require Export type programs cont int unit value_ctx shr_bor slice rptr slice_uniq
  slice_subtype slice_uniq_place place_resolve slice_own_place place_read place_root place_fat.
From lrust.typing Require Import ghost uniq_util place_own place_share place_shr. From lrust.typing Require Import tyapply.
From lrust.lang Require Import lang notation.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Import place_proj_cases.
Set Default Proof Using "Type".

(** * Shared slices

A shared reference to an array is unsized to a shared reference to a slice
([type_unsize_shr_instr]: the fat pointer is the pair of the address and the length); the
length of the slice is its metadata ([type_slice_len_instr]); an element is borrowed by a
runtime index, which must be in bounds ([type_slice_borrow_instr]), and read with a
guarded typed [Load].

A box of an array is unsized to a box of a slice ([type_unsize_own_instr]), whose length is
read ([type_slice_len_own_instr]), an element of which is read from the slice place of its
elements ([tctx_own_slice_to_oplace], split at the constant index by
[type_vplace_slice_split_const_instr], [type_read_place_instr]),
and which is freed ([type_delete_own_slice_instr]).

A box of a slice is split into a fat raw pointer and the permission of the slice
([typed_pptr_from_own_slice]); the length is read from the raw pointer
([type_rptr_len_instr]), and the two give back the box ([typed_pptr_to_own_slice]).

A unique borrow of an array is unsized to a unique borrow of a slice
([type_unsize_uniq_instr]), whose length is read ([type_slice_len_uniq_instr]), and whose
element at a runtime index is borrowed: the slice borrow is a place split at the index
([type_vplace_slice_split_path_instr] etc. at [K := PUniq α PHole]), its element is borrowed
([type_borrow_place_instr]), and the slice place is given up with the element borrowed
([tctx_drop_vplace_uniq]). The final value of a unique borrow of a slice has the length of the
current one, even if the borrow is not resolved ([uniq_bor_future_len], in [len_keep]).

A fat raw pointer and a borrowed permission of a slice give a shared or unique borrow of the
slice ([typed_pptr_borrow_slice], [typed_pptr_borrow_mut_slice]); a thin raw pointer is a
[ptr_ty] ([tctx_rptr_to_ptr]). A shared slice is retyped at a shorter lifetime
([tctx_subtype_shr_slice]). A box of a slice is a place whose leaf at the root, the whole slice, is
shared ([type_share_place_instr] at [POwn 0 PHole]). *)

Section slice_example.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).

  (*
  ```
  fn second(a: &[i32; 3]) -> (usize, i32) { let s: &[i32] = a; (s.len(), s[1]) }
  ```
  (the pair is returned as two values)
  *)
  Definition second : expr := (
    let: "s" := BinOp (ConstructWideOp (syn_ptr_type (at_thin_ptrₛ (sliceₛ (intₛ i32))))) "a" (MLit (VInt 3)) in  (* a as &[i32] *)
    let: "n" := UnOp MetaOp "s" in                                    (* s.len() *)
    let: "i" := MLit (VInt 1) in
    let: "e" := slice_elem "s" "i" (syn_bsize (intₛ i32)) in     (* &s[1] *)
    let: "v" := Load Na1Ord (MInt i32) "e" in                    (* s[1] *)
    Skip;; Skip;;                                                (* drop s, e *)
    jump: "return" ["n"; "v"])%E.

  Definition ret_nz : predl_trans' [intₛ usize; intₛ i32] (Π! [intₛ usize; intₛ i32]) :=
    λ post '-[n; z], post -[n; z].

  Lemma second_type ϝ α (k va: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ int_ty usize; vhd (vtl v) ◁ᵥ i32t] } ret_nz]
        +[va ◁ᵥ &shr{α} (array_ty 3 i32t)]
        (subst "return" k (subst "a" va second))
        (λ post '-[(_, xs)], λ mask π, post -[3%Z; phd (ptl xs)] mask π).
  Proof.
    rewrite /second /slice_elem. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &[i32] *)
      tylet (apply (type_unsize_shr_instr α 3 i32t); solve_typing).
      iIntros (s). pe_simpl_subst.
      (* s.len() *)
      tylet (apply (type_slice_len_instr α i32t)).
      iIntros (n). pe_simpl_subst.
      tyapply type_let.
      { apply (type_val_int_instr usize 1). rewrite /int_in_range /=. split; [lia|].
        have Hs := PTR_SIZE_pos. rewrite /int_modulus -(Z.pow_0_r 256).
        apply Z.pow_lt_mono_r; simpl; lia. }
      { solve_typing. } { reflexivity. }
      iIntros (i). pe_simpl_subst.
      (* &s[1] *)
      tylet (apply (type_slice_borrow_instr α i32t)).
      iIntros (e). pe_simpl_subst.
      (* s[1] *)
      tylet (apply (type_load_shr_ty_copy_instr α i32t); [apply _|solve_typing|solve_typing]).
      iIntros (vv). pe_simpl_subst.
      (* drop the references *)
      tyapply type_seq. { apply (type_resolve_val_instr s (&shr{α} (slice_ty i32t))).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      tyapply type_seq. { apply (type_resolve_val_instr e (&shr{α} i32t)). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret.
    }
    intros post [[l xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_nz /=. intros Hp.
    destruct xs as [x0 [x1 [x2 []]]]. eexists. split; [done|]. done.
  Qed.
  (** The element [s[1]] of the slice place at the root of a box: [s[1..]], in it [s[1..2]], its
      only element; its place. *)
  Notation Kc1 := (POwn 0 (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (0%Z: ~~ (intₛ i32)) PHole) (SliceLty (OfTy i32t)) (ConstLength 1)) (ConstLength 1))).

  Notation elem1 s := (PEElem (PESubL (ConstLength 1)
    (PESubR (ConstLength 1) (syn_bsize (intₛ i32)) ((PEVal s) .*{sliceₛ (intₛ i32)})))).

  Lemma Kc1_vexpr (vs: val) : pctx_vexpr Kc1 vs = pe_addr (elem1 vs).
  Proof. done. Qed.

  (*
  ```
  fn second_box(b: Box<[i32; 3]>) -> (usize, i32) {
    let s: Box<[i32]> = b; let n = s.len(); let v = s[1]; drop(s); (n, v)
  }
  ```
  *)
  Definition second_box : expr := (
    let: "s" := BinOp (ConstructWideOp (syn_ptr_type (boxₛ (sliceₛ (intₛ i32))))) "b" (MLit (VInt 3)) in  (* b as Box<[i32]> *)
    let: "n" := UnOp MetaOp "s" in                                    (* s.len() *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* s as a place; s[1] *)
    let: "v" := !ᶜ{MInt i32} (pe_addr (elem1 "s")) in        (* s[1] *)
    Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;              (* fold the slice place *)
    new_delete.delete [BinOp MultOp (UnOp MetaOp "s") #(syn_bsize (intₛ i32));
      #(syn_align (intₛ i32)); UnOp ThinPtrOp "s"];;                    (* drop(s) *)
    jump: "return" ["n"; "v"])%E.

  Lemma second_box_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ int_ty usize; vhd (vtl v) ◁ᵥ i32t] } ret_nz]
        +[vb ◁ᵥ own_ty 12 (array_ty 3 i32t)]
        (subst "return" k (subst "b" vb second_box))
        (λ post '-[(_, xs)], λ mask π, post -[3%Z; phd (ptl xs)] mask π).
  Proof.
    rewrite /second_box. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as Box<[i32]> *)
      tylet (by apply (type_unsize_own_instr 12 3 i32t)).
      iIntros (s). pe_simpl_subst.
      (* s.len() *)
      tylet (apply (type_slice_len_own_instr 0 i32t)).
      iIntros (n). pe_simpl_subst.
      (* s[1], from the place of s: s[..1] and s[1..], in s[1..] s[1..2] and s[2..] *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_own_slice_to_oplace. }
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ s (POwn 0 PHole) PHole i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ s (POwn 0 PHole)
          (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ s (POwn 0 PHole)
          (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
            (ConstLength 1)) i32t 1);
          [done|done|solve_typing]).
      cbn [pctx_plug happ].
      tyapply type_let.
      { rewrite -(Kc1_vexpr s).
        apply (type_read_place_instr _ _ _ s Kc1 (OfTy i32t) i32t static);
          [by constructor|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vv). pe_simpl_subst.
      (* fold s back *)
      tyseq (apply (type_vplace_slice_array_to_subslice_instr _ _ _ s (POwn 0 PHole)
          (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
            (ConstLength 1)) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ s (POwn 0 PHole)
          (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_join_const_instr _ _ _ s (POwn 0 PHole) PHole i32t 1);
          [done|done|solve_typing]).
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_oplace_slice_to_own. }
      (* drop(s) *)
      tyapply type_seq.
      { apply (type_delete_own_slice_instr 0 i32t s (const (const True))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret.
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_nz /=. intros Hp.
    destruct xs as [x0 [x1 [x2 []]]]. rewrite /trans_lower /=.
    split; [lia|]. split; [lia|]. split; [done|]. intros _. done.
  Qed.
  (*
  ```
  fn raw_len(b: Box<[i32; 3]>) -> usize {
    let s: Box<[i32]> = b;
    let (p, perm) = s.into_raw();         // p: *mut [i32] (fat), perm: PointsTo<[i32]>
    let n = p.len();
    let t = Box::from_raw(p, perm); drop(t); n
  }
  ```
  *)
  Definition raw_len : expr := (
    let: "s" := BinOp (ConstructWideOp (syn_ptr_type (boxₛ (sliceₛ (intₛ i32))))) "b" (MLit (VInt 3)) in  (* b as Box<[i32]> *)
    let: "perm" := GhostOp in                                    (* "s" is now the raw pointer *)
    let: "n" := UnOp MetaOp "s" in                                    (* p.len() *)
    let: "t" := PPtr2Own ["s"; "perm"] in                        (* back to a box *)
    new_delete.delete [BinOp MultOp (UnOp MetaOp "t") #(syn_bsize (intₛ i32));
      #(syn_align (intₛ i32)); UnOp ThinPtrOp "t"];;                    (* drop(t) *)
    jump: "return" ["n"])%E.

  Definition ret_n : predl_trans' [intₛ usize] (Π! [intₛ usize]) := λ post '-[n], post -[n].

  Lemma raw_len_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vb ◁ᵥ own_ty 12 (array_ty 3 i32t)]
        (subst "return" k (subst "b" vb raw_len))
        (λ post '-[_], λ mask π, post -[3%Z] mask π).
  Proof.
    rewrite /raw_len /GhostOp. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* b as Box<[i32]> *)
      tylet (by apply (type_unsize_own_instr 12 3 i32t)).
      iIntros (s). pe_simpl_subst.
      (* into_raw *)
      tylet (apply (typed_pptr_from_own_slice 0 s i32t)).
      iIntros (perm). pe_simpl_subst.
      (* p.len() *)
      tylet (apply (type_rptr_len_instr s)).
      iIntros (n). pe_simpl_subst.
      (* from_raw *)
      tylet (apply (typed_pptr_to_own_slice perm s i32t)).
      iIntros (t). pe_simpl_subst.
      (* drop(t) *)
      tyapply type_seq.
      { apply (type_delete_own_slice_instr 0 i32t t (const (const True))). apply resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret.
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros Hp.
    destruct xs as [x0 [x1 [x2 []]]]. split; [done|]. split; [done|]. intros _. done.
  Qed.

  (** The place [s[i]]: the element at the index [i] of the referent of the reference [s]. *)
  Notation elem s i := (PEElem (PESubL (ConstLength 1)
    (PESubR (VariableLength i) (syn_bsize (intₛ i32)) ((PEVal s) .*{sliceₛ (intₛ i32)})))).

  (*
  ```
  fn elem_mut<'a>(a: &'a mut [i32; 3], i: usize) -> (usize, &'a mut i32) {
    let s: &mut [i32] = a; let n = s.len(); (n, &mut s[i])
  }
  ```
  *)
  Definition elem_mut : expr := (
    let: "s" := BinOp (ConstructWideOp (syn_ptr_type (uniq_borₛ (sliceₛ (intₛ i32))))) "a" (MLit (VInt 3)) in  (* a as &mut [i32] *)
    let: "n" := UnOp MetaOp "s" in                                    (* s.len() *)
    Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;       (* s as a place; s[i] *)
    let: "e" := &ᵘ (pe_ptr (elem "s" "i")) in               (* &mut s[i] *)
    jump: "return" ["n"; "e"])%E.

  Definition ret_nu : predl_trans' [intₛ usize; uniq_borₛ (intₛ i32)]
      (Π! [intₛ usize; uniq_borₛ (intₛ i32)]) :=
    λ post '-[n; e], post -[n; e].

  (** The element of the slice place of [s] (see [examples/slice_borrow.v]). *)
  Notation Ks1 vi := (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength (of_val vi))).
  Notation Ks2 vi := (PConcatR (SliceLty (OfTy i32t))
    (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1)) (VariableLength (of_val vi))).
  Notation Kel κ vi := (PUniq κ (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (𝔄:=intₛ i32) 0%Z PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma Kel_vptr κ (vs vi: val) : pctx_vptr (Kel κ vi) vs = pe_ptr (elem vs vi).
  Proof. done. Qed.

  (** For [i < 3]: the element borrow [e] has the current value [a[i]], and the final value
      of [a] is that of [a] with [e]'s final value at [i]. The slice borrow is a place, split at
      [i] ([type_vplace_slice_split_path_instr]); the element is borrowed
      ([type_borrow_place_instr]) and the slice place is given up with the element borrowed
      ([tctx_drop_vplace_uniq]). *)
  Lemma elem_mut_type ϝ α (k va vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ int_ty usize; vhd (vtl v) ◁ᵥ &uniq{α} i32t] } ret_nu]
        +[va ◁ᵥ &uniq{α} (array_ty 3 i32t); vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "a" va (subst "i" vi elem_mut)))
        (λ post '-[a; i], λ mask π, ((i < 3)%Z ∧ ∀ e: ~~(uniq_borₛ (intₛ i32)),
          array_to_list (uniq_bor_current a) !! Z.to_nat i = Some (uniq_bor_current e) →
          parray_to_list (uniq_bor_future a π) =
            <[Z.to_nat i := uniq_bor_future e π]> (array_to_list (uniq_bor_current a)) →
          post -[3%Z; e] mask π)%type).
  Proof.
    rewrite /elem_mut. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* a as &mut [i32] *)
      tylet (apply (type_unsize_uniq_instr α 3 i32t); [solve_typing|apply lctx_lft_incl_static]).
      iIntros (s). pe_simpl_subst.
      (* s.len() *)
      tylet (apply (type_slice_len_uniq_instr α i32t)).
      iIntros (n). pe_simpl_subst.
      (* s as a place; split at i, then at 1; s[i..i+1] as an array of one element *)
      tyapply type_seq. { apply (type_uniq_slice_to_vplace_instr _ _ _ s α i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      tyseq (apply (type_vplace_slice_split_path_instr _ _ _ s (PUniq α PHole) PHole i32t vi);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_split_const_instr _ _ _ s (PUniq α PHole) (Ks1 vi) i32t 1);
          [done|done|solve_typing]).
      tyseq (apply (type_vplace_slice_subslice_to_array_instr _ _ _ s (PUniq α PHole) (Ks2 vi) i32t 1);
          [done|done|solve_typing]).
      (* &mut s[i], at α *)
      tyapply type_let.
      { rewrite -(Kel_vptr α).
        apply (type_borrow_place_instr _ _ _ s (Kel α vi) α i32t);
          [done|solve_typing|simpl; solve_typing..]. }
      { solve_typing. } { reflexivity. }
      iIntros (e). pe_simpl_subst.
      (* give up s with the element borrowed *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l +[_; _] +[_] +[_]). eapply (tctx_incl_frame_r +[_] +[] +[_]).
        apply tctx_drop_vplace_uniq;
          [solve_typing|done|]. simpl. split_and!; try done; by intros ???. }
      ty_jump_ret.
    }
    intros post [a [i []]] mask π. simpl.
    destruct a as [[[[[l [c0 [c1 [c2 []]]]] ξi] d0] g0] idx0].
    rewrite /trans_upper /trans_tail /trans_lower /ret_nu /=. intros [Hi Hspec] b Hb Ha.
    destruct b as [[[[[lb xs] ξb] db] gb] idxb]. simpl in Hb |- *.
    have Hl : length xs = 3%nat by rewrite Hb.
    split; [lia|]. intros Hk. rewrite Hk.
    have Hlt : (Z.to_nat i < length xs)%nat by lia.
    destruct (lookup_lt_is_Some_2 xs (Z.to_nat i) Hlt) as [x Hx].
    rewrite (drop_S xs x (Z.to_nat i) Hx) /=.
    split; [lia|]. split; [done|].
    intros m1 Hm1 Hfin. destruct m1 as [[[[[l1 y1] ζ1] d1] g1] idx1]. simpl in Hm1. subst y1.
    have Hfb : uniq_bor_future (𝔄:=sliceₛ (intₛ i32)) (lb, xs, ξb, db, gb, idxb) π =
      <[Z.to_nat i := uniq_bor_future (𝔄:=intₛ i32) (l1, x, ζ1, d1, g1, idx1) π]> xs.
    { rewrite Hfin insert_take_drop //.
      rewrite !(imap_place_in (𝔄:=intₛ i32)) !fmap_app -!list_fmap_compose /= drop_0.
      erewrite !(list_fmap_ext _ id); [rewrite !list_fmap_id|done..]. f_equal. f_equal.
      generalize (drop (S (Z.to_nat i)) xs). intros ys. induction ys as [|y ys IH]; [done|].
      by rewrite /= IH. }
    rewrite Hl. apply Hspec; [by rewrite -Hb|].
    rewrite Ha Hfb Hb /=. have Hi' : (Z.to_nat i < 3)%nat by lia.
    destruct (Z.to_nat i) as [|[|[|?]]]; [done..|lia].
  Qed.

  (*
  ```
  fn len_keep<'a>(s: &'a mut [i32]) -> (usize, &'a mut [i32]) { (s.len(), s) }
  ```
  *)
  Definition len_keep : expr := (
    let: "n" := UnOp MetaOp "s" in                                    (* s.len() *)
    jump: "return" ["n"; "s"])%E.

  Definition ret_ns : predl_trans' [intₛ usize; uniq_borₛ (sliceₛ (intₛ i32))]
      (Π! [intₛ usize; uniq_borₛ (sliceₛ (intₛ i32))]) :=
    λ post '-[n; s], post -[n; s].

  (** The spec promises that the final value of [s] has the length of its current value
      ([length (^s) = s.len()]), although [s] is not resolved (it is returned): this is
      [uniq_bor_future_len], the slice instance of [uniq_bor_future_pmeta]. *)
  Lemma len_keep_type ϝ α (k vs: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 2, +[vhd v ◁ᵥ int_ty usize; vhd (vtl v) ◁ᵥ &uniq{α} (slice_ty i32t)] }
          ret_ns]
        +[vs ◁ᵥ &uniq{α} (slice_ty i32t)]
        (subst "return" k (subst "s" vs len_keep))
        (λ post '-[s], λ mask π, (
          length (uniq_bor_future s π) = length (uniq_bor_current s) →
          post -[Z.of_nat (length (uniq_bor_current s)); s] mask π)%type).
  Proof.
    rewrite /len_keep. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* the length of the final value of s *)
      tyapply typed_body_tctx_incl.
      { apply (uniq_bor_future_len _ _ α i32t). solve_typing. }
      (* s.len() *)
      tylet (apply (type_slice_len_uniq_instr α i32t)).
      iIntros (n). pe_simpl_subst.
      ty_jump_ret.
    }
    intros post [s []] mask π. by rewrite /ret_ns /=.
  Qed.

  (*
  ```
  fn raw_borrow_len(p: *const [i32], perm: &PointsTo<[i32]>) -> usize {
    let s: &[i32] = p.borrow(perm); s.len()
  }
  ```
  *)
  Definition raw_borrow_len : expr := (
    let: "s" := PPtrBorrow ["p"; "r"] in                         (* p.borrow(perm) *)
    let: "n" := UnOp MetaOp "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    jump: "return" ["n"])%E.

  Lemma raw_borrow_len_type ϝ α (k vp vr: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vp ◁ᵥ rptr_ty MKLen; vr ◁ᵥ &shr{α} (points_to_ty (slice_ty i32t))]
        (subst "return" k (subst "p" vp (subst "r" vr raw_borrow_len)))
        (λ post '-[(l, pm); (_, ((l', _), xs))], λ mask π,
          (l = l' ∧ pm = PMLen (length xs) ∧ post -[Z.of_nat (length xs)] mask π)%type).
  Proof.
    rewrite /raw_borrow_len. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tylet (apply (typed_pptr_borrow_slice α vp vr i32t)).
      iIntros (s). pe_simpl_subst.
      tylet (apply (type_slice_len_instr α i32t)).
      iIntros (n). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr s (&shr{α} (slice_ty i32t))).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      ty_jump_ret.
    }
    intros post [[l pm] [[c [[l' bs] xs]] []]] mask π. simpl.
    rewrite /trans_upper /trans_tail /ret_n /=. intros (-> & -> & Hp).
    split; [done|]. split; [done|]. done.
  Qed.

  (*
  ```
  fn raw_borrow_mut<'a>(p: *mut [i32], perm: &'a mut PointsTo<[i32]>) -> &'a mut [i32] {
    p.borrow_mut(perm)
  }
  ```
  *)
  Definition raw_borrow_mut : expr := (
    let: "s" := PPtrMutBorrow ["p"; "r"] in                      (* p.borrow_mut(perm) *)
    jump: "return" ["s"])%E.

  Definition ret_s : predl_trans' [uniq_borₛ (sliceₛ (intₛ i32))]
      (Π! [uniq_borₛ (sliceₛ (intₛ i32))]) := λ post '-[s], post -[s].

  (** The new borrow has the current slice of the permission; the final value of the
      permission is the final slice of the new borrow, at the final bytes of the new borrow. *)
  Lemma raw_borrow_mut_type ϝ α (k vp vr: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ &uniq{α} (slice_ty i32t)] } ret_s]
        +[vp ◁ᵥ rptr_ty MKLen; vr ◁ᵥ &uniq{α} (points_to_ty (slice_ty i32t))]
        (subst "return" k (subst "p" vp (subst "r" vr raw_borrow_mut)))
        (λ post '-[(l, pm); r], λ mask π,
          (l = bx_thin_ptr (uniq_bor_current r) ∧ pm = PMLen (length (bx_val (uniq_bor_current r))) ∧
          ty_vvalid (slice_ty i32t) l (bx_val (uniq_bor_current r)) ∧
          ∀ s: ~~(uniq_borₛ (sliceₛ (intₛ i32))),
            uniq_bor_current s = bx_val (uniq_bor_current r) → uniq_bor_thin_ptr s = l →
            uniq_bor_future r π = ((l, uniq_bor_fbytes s π), uniq_bor_future s π) →
            post -[s] mask π)%type).
  Proof.
    rewrite /raw_borrow_mut. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply type_let.
      { apply (typed_pptr_borrow_mut_slice α vp vr i32t). solve_typing. }
      { solve_typing. } { reflexivity. }
      iIntros (s). pe_simpl_subst.
      ty_jump_ret.
    }
    intros post [[l pm] [r []]] mask π. destruct r as [[[[[c [[l' bs] xs]] ξi] d] g] idx]. simpl.
    rewrite /trans_upper /trans_tail /ret_s /=. intros (-> & -> & Hv & Hp).
    split; [done|]. split; [done|]. split; [done|]. intros s Hc Hl Hf. by apply Hp.
  Qed.

  (*
  ```
  fn thin_to_fat(p: *const [i32; 3]) -> *const [i32] { p as *const [i32] }
  ```
  (a thin [PPtr] is a thin raw pointer [rptr_ty MKThin], and back)
  *)
  Definition thin_to_fat : expr := (
    let: "q" := BinOp (ConstructWideOp (PTRaw MKLen)) "p" (MLit (VInt 3)) in         (* p as *const [i32] *)
    jump: "return" ["q"])%E.

  Definition ret_r : predl_trans' [rptrₛ MKLen] (Π! [rptrₛ MKLen]) := λ post '-[q], post -[q].

  Lemma thin_to_fat_type ϝ (k vp: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ rptr_ty MKLen] } ret_r]
        +[vp ◁ᵥ rptr_ty MKThin]
        (subst "return" k (subst "p" vp thin_to_fat))
        (λ post '-[(l, _)], λ mask π, post -[(l, PMLen 3)] mask π).
  Proof.
    rewrite /thin_to_fat. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl. { apply tctx_rptr_to_ptr. }
      tyapply type_let.
      { apply (type_unsize_rptr_instr 3). apply array_len_range, _. }
      { solve_typing. } { reflexivity. }
      iIntros (q). pe_simpl_subst.
      ty_jump_ret.
    }
    intros post [[l pm] []] mask π. simpl. rewrite /trans_upper /trans_tail /ret_r /=. done.
  Qed.

  (** A shared slice at a shorter lifetime ([tctx_subtype_shr_slice]). *)
  Lemma shorten_slice_incl α β p :
    tctx_incl [β ⊑ₑ α] [] +[p ◁ᵥ &shr{α} (slice_ty i32t)] +[p ◁ᵥ &shr{β} (slice_ty i32t)]
      (λ post '-[a], post -[a]).
  Proof.
    eapply tctx_incl_ext.
    { apply (tctx_subtype_shr_slice α β i32t i32t idₛ); [solve_typing|apply subtype_refl]. }
    intros post [[l xs] []] mask π. by rewrite /= list_fmap_id.
  Qed.

  (*
  ```
  fn box_len_ref(b: Box<[i32]>) -> Box<[i32]> {
    { let s: &[i32] = &*b; s.len(); }   // a shared reborrow of the slice
    b
  }
  ```
  The box of the slice is a place whose leaf at the root is the whole slice
  ([tctx_own_to_oplace_gen]); it is shared whole ([type_share_place_instr] at [POwn 0 PHole]: the shared
  reference is the fat pointer [b] itself), and unblocked after the lifetime
  ([unblock_tctx_oplace_shr] at the empty context).
  *)
  Definition box_len_ref : expr := (
    Newlft;;
    let: "s" := &ˢ (pe_ptr ((PEVal "b") .*{sliceₛ (intₛ i32)})) in  (* &*b *)
    let: "k" := UnOp MetaOp "s" in                                    (* s.len() *)
    Skip;;                                                       (* drop s *)
    Endlft;;                                                     (* unblock b *)
    jump: "return" ["b"])%E.

  Definition ret_b : predl_trans' [boxₛ (sliceₛ (intₛ i32))] (Π! [boxₛ (sliceₛ (intₛ i32))]) :=
    λ post '-[b], post -[b].

  Lemma box_len_ref_type ϝ (k vb: val) :
    ⊢ typed_body [] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ own_slice i32t] } ret_b]
        +[vb ◁ᵥ own_slice i32t]
        (subst "return" k (subst "b" vb box_len_ref))
        (λ post '-[((l, _), xs)], λ mask π, (∀ fb, post -[((l, fb), xs)] mask π)%type).
  Proof.
    rewrite /box_len_ref. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { apply (tctx_own_to_oplace_gen _ _ vb 0 (slice_ty i32t)). by right. }
      (* &*b *)
      tyapply (type_newlft []). iIntros (κ).
      tylet (eapply (type_share_place_instr _ _ _ vb (POwn 0 PHole) κ (OfTy (slice_ty i32t)) (slice_ty i32t));
          [done|apply lty_sleaf_ofty; solve_typing|simpl; solve_typing..]).
      iIntros (vs). pe_simpl_subst.
      (* s.len() *)
      tylet (apply (type_slice_len_instr κ i32t)).
      iIntros (vk). pe_simpl_subst.
      tyapply type_seq. { apply (type_resolve_val_instr vs (&shr{κ} (slice_ty i32t))).
        apply resolve_just. }
      { solve_typing. } { reflexivity. }
      (* end κ: unblock b *)
      tyapply (type_endlft _ _ _ _ κ).
      { solve_typing. }
      { apply unblock_tctx_cons_just.
        apply (unblock_tctx_oplace_shr _ _ _ PHole (slice_ty i32t)).
        apply unblock_tctx_nil. }
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]). apply tctx_oplace_to_own. }
      ty_jump_ret with (apply resolve_tctx_cons_just; apply resolve_tctx_nil).
    }
    intros post [[[l bs] xs] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_b /=. intros Hp _.
    intros [k' [x' []]] (_ & -> & _). apply Hp.
  Qed.
  (*
  ```
  fn shr_box_len(b: &Box<[i32]>) -> usize { let s: &[i32] = &**b; s.len() }
  ```
  The shared reference [b] is a place whose view is the box ([tctx_vplace_unfold_shr]), seen
  as an owned pointer to its slice ([tctx_change_vplace_shr]); the whole pointee of the box is
  shared below the shared reference ([type_share_place_instr] at [PShr κ (POwn 0 PHole)],
  [pctx_sbox]: the new reference is the fat pointer loaded from [b]).
  *)
  Definition shr_box_len : expr := (
    let: "s" := &ˢ (pe_ptr ((PEVal "b") .*{boxₛ (sliceₛ (intₛ i32))} .*{sliceₛ (intₛ i32)})) in
                                                                 (* &**b *)
    let: "k" := UnOp MetaOp "s" in                                    (* s.len() *)
    jump: "return" ["k"])%E.

  Lemma shr_box_len_type ϝ κ (k vb: val) :
    ⊢ typed_body [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed,
          λ v: vec val 1, +[vhd v ◁ᵥ int_ty usize] } ret_n]
        +[vb ◁ᵥ &shr{κ} (own_slice i32t)]
        (subst "return" k (subst "b" vb shr_box_len))
        (λ post '-[(_, (_, xs))], post -[Z.of_nat (length xs)]).
  Proof.
    rewrite /shr_box_len. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans; [apply tctx_vplace_unfold_shr|].
        apply (tctx_change_vplace_shr _ _ vb κ PHole (OfTy (own_slice i32t))
          (OwnPtrLty 0 (OfTy (slice_ty i32t)))); [done|done|by intros|solve_lty_wf_to]. }
      (* &**b *)
      tylet (eapply (type_share_place_instr _ _ _ vb (PShr κ (POwn 0 PHole)) κ
          (OfTy (slice_ty i32t)) (slice_ty i32t) (OfTy (slice_ty i32t)));
          [done|by split|simpl; solve_typing..]).
      iIntros (vs). pe_simpl_subst.
      (* s.len() *)
      tylet (apply (type_slice_len_instr κ i32t)).
      iIntros (vn). pe_simpl_subst.
      ty_jump_ret with (apply resolve_tctx_just).
    }
    intros post [[l [lb xs]] []] mask π. simpl.
    rewrite /trans_upper /trans_tail /trans_lower /ret_n /=. done.
  Qed.
End slice_example.
