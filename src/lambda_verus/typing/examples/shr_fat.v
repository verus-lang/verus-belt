From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice
  place_own place_pshr place_read place_share place_slice place_fat place_proj_cases place_proj_base.
From lrust.typing Require Import tyapply uniq_util place_proj.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Fat nodes in shared views ([design_docs/rule-simplification.md])

- [get_box_slice]: [b[i]] for [b: &Box<[i32]>]: the box below the root shared reference is a
  fat owned pointer ([POwn] with an unsized pointee in a view: its sharing is
  metadata-aware, [own_ty]). The referent of [b] is viewed as the owned pointer to a slice
  place ([tctx_change_vplace_shr]), split at [i] and [1] ([tctx_vplace_shr_split_path],
  [tctx_vplace_shr_split_const], [tctx_vplace_shr_subslice_to_array]); the element is read
  with the generic place read rule at [Kbel], whose place dereferences the fat pointer of the
  box ([pctx_vexpr]: [pe_addr (bel b i)]); the view is then folded back.
- [share_box_slice_elem]: [&( **b)[i]], the same element shared ([type_share_place_instr]).
- [box_shr_tail]: [&( *q).data] for [q: Box<&S>] ([S] of [examples/tstruct.v]): the tail of
  the referent of a shared reference that is not the root ([type_share_place_instr] on a tail
  path below the first shared reference, [pctx_stail]: the stored fat pointer is loaded once,
  its address and metadata give the fat pointer to the tail, [widen]).
- [box_shr_whole], [shr_whole]: [&**q] (= [&( **q)[..]]) for [q: Box<&[i32]>] (the stored fat
  pointer loaded) and [&*r] for [r: &[i32]] (the root reference itself): the whole referent of
  a shared reference shared again ([type_share_place_instr], [pctx_stail]).
- [box_shr_tail_index]: [( *q).data[1]] for [q: Box<&S>]: below the shared reference stored in
  the box, the struct is unfolded ([type_unfold_vplace_tstruct_instr]), its tail leaf becomes a
  slice place ([type_tstruct_tail_to_slice_instr]), split at [1] and [1]
  ([type_vplace_slice_split_const_instr], [type_vplace_slice_subslice_to_array_instr]; the
  preconditions give [2 ≤ len]); the element is read with the generic place read rule (at the
  place [elem_q q (ConstLength 1)]).
- [box_shr_tail_rindex], [box_shr_tail_rindex_share]: [( *q).data[i]] and [&( *q).data[i]] at a
  runtime index [i]: the same steps, the tail split at [i] by
  [type_vplace_slice_split_path_instr], which consumes the index ([box_shr_tail_split]), then the
  generic read and share rules (no dedicated rule). *)

Section shr_fat.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition Bt := own_ty 0 (slice_ty i32t).

  (** The element [( **b)[i]] of the view of the referent of [b: &Box<[i32]>]. *)
  Notation Kbel α vi := (PShr α (POwn 0 (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi))))).

  (** The place [r[i]] of a slice place [r]: the first element of [r[i..]]. *)
  Notation elem_at r px := (PEElem (PESubL (ConstLength 1) (PESubR px (syn_bsize i32ₛ) r))).
  (** Its place: [( **b)[i]], the referent of the box that is the referent of [b]. *)
  Notation bel b i := (elem_at ((PEVal b) .*{boxₛ (sliceₛ i32ₛ)} .*{sliceₛ i32ₛ})
    (VariableLength i)).

  Lemma Kbel_vexpr α (vb vi: val) : pctx_vexpr (Kbel α vi) vb = pe_addr (bel vb vi).
  Proof. done. Qed.
  Lemma Kbel_vptr α (vb vi: val) : pctx_vptr (Kbel α vi) vb = pe_ptr (bel vb vi).
  Proof. done. Qed.

  Definition ret_z : predl_trans' [i32ₛ] i32ₛ := λ post '-[z], post z.

  (*
  ```
  fn get_box_slice(b: &Box<[i32]>, i: usize) -> i32 { b[i] }
  ```
  *)
  Definition get_box_slice : expr := (
    let: "r" := !ᶜ{MInt i32} (pe_addr (bel "b" "i")) in
    jump: "return" ["r"])%E.

  Lemma get_box_slice_type ϝ α (k vb vi: val) :
    ⊢ typed_body [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] (InvCtx [] ϝ AtomicClosed)
        [k ◁cont{[ϝ ⊑ₗ []], InvCtx [] ϝ AtomicClosed, λ v: vec val 1, +[vhd v ◁ᵥ i32t] } ret_z]
        +[vb ◁ᵥ &shr{α} Bt; vi ◁ᵥ int_ty usize]
        (subst "return" k (subst "b" vb (subst "i" vi get_box_slice)))
        (λ post '-[(_, (_, xs)); i], λ mask π,
          ((Z.to_nat i < length xs)%nat ∧ post (xs !!! Z.to_nat i) mask π : Prop)).
  Proof.
    rewrite /get_box_slice. pe_simpl_subst.
    tyapply typed_body_impl; last first. {
      (* the referent of b as a box of a slice place; its element i *)
      tyapply typed_body_tctx_incl.
      { eapply tctx_incl_trans; [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_ty_to_vplace|].
        eapply tctx_incl_trans;
          [eapply (tctx_incl_frame_r +[_] +[_]); apply tctx_vplace_unfold_shr|].
        eapply tctx_incl_trans;
          [eapply (tctx_incl_frame_r +[_] +[_]);
           apply (tctx_change_vplace_shr _ _ _ _ PHole (OfTy Bt) (OwnPtrLty 0 (SliceLty (OfTy i32t))));
           [done| |by intros; simpl|solve_lty_wf_to]|].
        { apply lty_num_receipts_le_of_eq; fun_ext=> e. by fun_ext=> mm. }
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_split_path _ _ _ _ (POwn 0 PHole) i32t vi)|].
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_split_const _ _ _ _
            (POwn 0 (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength (of_val vi)))) i32t 1)|].
        apply (tctx_vplace_shr_subslice_to_array _ _ _ _
          (POwn 0 (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
            (VariableLength (of_val vi)))) i32t 1). }
      cbn [pctx_plug happ].
      (* b[i] *)
      tyapply type_let.
      { rewrite -(Kbel_vexpr α).
        apply (type_read_place_instr _ _ _ vb (Kbel α vi) (OfTy i32t) i32t static);
          [done|apply _|solve_typing|solve_typing]. }
      { solve_typing. } { reflexivity. }
      iIntros (vr). pe_simpl_subst.
      (* fold the view back, return b[i] *)
      tyapply typed_body_tctx_incl.
      { eapply (tctx_incl_frame_l _ _ +[_]).
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_array_to_subslice _ _ _ _
            (POwn 0 (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
              (VariableLength (of_val vi)))) i32t 1)|].
        eapply tctx_incl_trans;
          [apply (tctx_vplace_shr_join_const _ _ _ _
            (POwn 0 (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength (of_val vi)))) i32t 1)|].
        apply (tctx_vplace_shr_join_path _ _ _ _ (POwn 0 PHole) i32t vi). }
      ty_jump_ret with (apply resolve_tctx_just).
    }
    intros post [[l [l' xs]] [i []]] mask π [Hi Hspec].
    rewrite /trans_upper /trans_tail /trans_lower /ret_z /=.
    split; [lia|]. intros Heq. rewrite Heq.
    destruct (drop (Z.to_nat i) xs) as [|y ys] eqn:Hd.
    { apply (f_equal length) in Hd. rewrite length_drop /= in Hd. lia. }
    simpl. split; [lia|]. split; [done|].
    have Hy : xs !! Z.to_nat i = Some y.
    { rewrite -(Nat.add_0_r (Z.to_nat i)) -lookup_drop Hd. done. }
    rewrite (list_lookup_total_correct _ _ _ Hy) in Hspec. exact Hspec.
  Qed.

  (** The view of the referent of [b: &Box<[i32]>] split at [i] and [1], and [&( **b)[i]]. *)
  Notation BpS vi := (OwnPtrLty 0 (ConcatLty (SliceLty (OfTy i32t))
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi)))).

  Lemma share_box_slice_elem ϝ α I (vb vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vb ◁ₗ ShrLty (BpS vi) α]
      (&ˢ (pe_ptr (bel vb vi)))
      (λ v, +[v ◁ᵥ &shr{α} i32t; vb ◁ₗ ShrLty (BpS vi) α])
      (λ post '-[x], post -[(pctx_vloc (Kbel α vi) (lty_size (OfTy i32t)) x.1,
        pctx_get (Kbel α vi) x.1); x]).
  Proof.
    rewrite -(Kbel_vptr α).
    eapply (type_share_place_instr _ _ _ vb (Kbel α vi) α (OfTy i32t) i32t);
      [done|by split|simpl; solve_typing..].
  Qed.

  Notation usizet := (int_ty usize).
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).
  (** The view of the referent of [q], its tail a leaf. *)
  Notation SpS := (GStructLty S_head true +[OfTy usizet; OfTy (slice_ty i32t)]).

  Notation Kqd α := (POwn 16 (PShr α (GPField S_head true +[OfTy usizet]
    (PHole (𝔅:=sliceₛ i32ₛ)) +[]))).

  (** The tail [( *q).data] of the referent of the shared reference in the box [q], and its
      element at [px]. *)
  Notation dat_q q := ((PEVal q) .*{at_thin_ptrₛ Sₛ} .*{Sₛ} .[S_data_offset; MKLen]).
  Notation elem_q q px := (elem_at (dat_q q) px).

  Lemma box_shr_tail_expr α (vq: val) : pctx_vptr (Kqd α) vq = pe_ptr (dat_q vq).
  Proof. by rewrite /pctx_vptr /= S_goffsets_data. Qed.

  (** [let t = &( *q).data;] for [q: Box<&S>]: [*q] viewed ([type_unfold_vplace_shr_instr]) as
      the struct with its tail a leaf ([type_unfold_vplace_tstruct_instr]), the tail shared. *)
  Lemma box_shr_tail ϝ α I (vq: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} OfTy (&shr{α} S_ty)]
      (Seq Skip Skip;; Seq Skip Skip;;
        &ˢ (pe_ptr (dat_q vq)))
      (λ v, +[v ◁ᵥ &shr{α} (slice_ty i32t); vq ◁ₗown{16} ShrLty SpS α])
      (λ post '-[x], post -[(x.1.2.1 +ₗ S_data_offset, plast x.1.2.2); x]).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (type_unfold_vplace_shr_instr _ _ _ vq (POwn 16 PHole) α S_ty); solve_typing|].
      eapply typed_instr_seq; [apply _|
        apply (type_unfold_vplace_tstruct_instr _ _ _ vq S_head (POwn 16 (PShr α PHole))
          +[usizet] i32t); [done|solve_typing]|].
      rewrite -(box_shr_tail_expr α).
      apply (type_share_place_instr _ _ _ vq (Kqd α) α (OfTy (slice_ty i32t)) (slice_ty i32t));
        [done|by split|solve_typing|solve_typing]. }
    intros post [x []] mask π Hp. rewrite /pctx_vloc /= /struct_goffset S_goffsets_data. exact Hp.
  Qed.

  (** The view of the referent of [q] with its tail split at [1] and [1], and [( *q).data[1]]. *)
  Notation Sp1 := (GStructLty S_head true +[OfTy usizet; ConcatLty (SliceLty (OfTy i32t))
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty (OfTy i32t)) (ConstLength 1)) (ConstLength 1)]).
  Notation Kq1 α := (POwn 16 (PShr α (GPField S_head true +[OfTy usizet] (PConcatR (SliceLty (OfTy i32t))
    (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty (OfTy i32t)) (ConstLength 1)) (ConstLength 1)) +[]))).

  Lemma Kq1_vexpr α (vq: val) : pctx_vexpr (Kq1 α) vq = pe_addr (elem_q vq (ConstLength 1)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  Lemma box_shr_tail_index ϝ α I (vq: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} OfTy (&shr{α} S_ty)]
      (Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;
        Seq Skip Skip;; !ᶜ{MInt i32} (pe_addr (elem_q vq (ConstLength 1))))
      (λ v, +[v ◁ᵥ i32t; vq ◁ₗown{16} ShrLty Sp1 α])
      (λ post '-[x], λ mask π, (2 ≤ length (plast x.1.2.2))%nat ∧
        post -[plast x.1.2.2 !!! 1%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (type_unfold_vplace_shr_instr _ _ _ vq (POwn 16 PHole) α S_ty); solve_typing|].
      eapply typed_instr_seq; [apply _|
        apply (type_unfold_vplace_tstruct_instr _ _ _ vq S_head (POwn 16 (PShr α PHole))
          +[usizet] i32t); [done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_tstruct_tail_to_slice_instr _ _ _ vq S_head (POwn 16 (PShr α PHole))
          +[OfTy usizet] i32t); [done|done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_vplace_slice_split_const_instr _ _ _ vq (Kqd α) PHole i32t 1);
          [done|done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_vplace_slice_split_const_instr _ _ _ vq (Kqd α)
          (PConcatR (SliceLty (OfTy i32t)) PHole (ConstLength 1)) i32t 1); [done|done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_vplace_slice_subslice_to_array_instr _ _ _ vq (Kqd α)
          (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
            (ConstLength 1)) i32t 1); [done|done|solve_typing]|].
      rewrite -(Kq1_vexpr α).
      apply (type_read_place_instr _ _ _ vq (Kq1 α) (OfTy i32t) i32t static);
        [by split|apply _|solve_typing|solve_typing]. }
    intros post [[[[l bs] [l' [n [ys []]]]] ζ] []] mask π [Hl Hp]. simpl in *.
    destruct ys as [|y0 [|y1 ys]]; simpl in *; [lia|lia|]. split_and!; [lia|lia|done|done].
  Qed.


  (** [&**q] for [q: Box<&[i32]>]: the stored fat pointer, loaded, is the new shared reference. *)
  Lemma box_shr_whole ϝ α I (vq: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} OfTy (&shr{α} (slice_ty i32t))]
      (Seq Skip Skip;; &ˢ (pe_ptr ((PEVal vq) .*{at_thin_ptrₛ (sliceₛ i32ₛ)} .*{sliceₛ i32ₛ})))
      (λ v, +[v ◁ᵥ &shr{α} (slice_ty i32t);
        vq ◁ₗown{16} ShrLty (OfTy (slice_ty i32t)) α])
      (λ post '-[x], post -[(x.1.2.1, x.1.2.2); x]).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (type_unfold_vplace_shr_instr _ _ _ vq (POwn 16 PHole) α (slice_ty i32t));
          solve_typing|].
      apply (type_share_place_instr _ _ _ vq (POwn 16 (PShr α PHole)) α
        (OfTy (slice_ty i32t)) (slice_ty i32t)); [done|by split|solve_typing|solve_typing]. }
    intros post [x []] mask π Hp. exact Hp.
  Qed.

  (** [&*r] for [r: &[i32]] (a root shared reference as a place): the reference itself. *)
  Lemma shr_whole ϝ α I (vr: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vr ◁ₗ ShrLty (OfTy (slice_ty i32t)) α]
      (&ˢ (pe_ptr ((PEVal vr) .*{sliceₛ i32ₛ})))
      (λ v, +[v ◁ᵥ &shr{α} (slice_ty i32t); vr ◁ₗ ShrLty (OfTy (slice_ty i32t)) α])
      (λ post '-[x], post -[(x.1.1, x.1.2); x]).
  Proof.
    apply (type_share_place_instr _ _ _ vr (PShr α PHole) α
      (OfTy (slice_ty i32t)) (slice_ty i32t)); [done|by split|solve_typing|solve_typing].
  Qed.


  (** [( *q).data[i]] and [&( *q).data[i]] for [q: Box<&S>] at a runtime index [i]: the view
      below the stored shared reference is changed to the struct with its tail split at [i] and
      [1] ([box_shr_tail_split]; the index is consumed, its value is the length of the left
      part); the element is read or shared by the generic rules (no dedicated rule). *)
  Notation Spi vi := (GStructLty S_head true +[OfTy usizet; ConcatLty (SliceLty (OfTy i32t))
    (ConcatLty (ArrayLty 1 (OfTy i32t)) (SliceLty (OfTy i32t)) (ConstLength 1))
    (VariableLength (of_val vi))]).
  Notation Kqi α vi := (POwn 16 (PShr α (GPField S_head true +[OfTy usizet]
    (PConcatR (SliceLty (OfTy i32t)) (PConcatL (PElem (𝔄:=i32ₛ) 0%Z PHole) (SliceLty (OfTy i32t))
      (ConstLength 1)) (VariableLength (of_val vi))) +[]))).

  Lemma Kqi_vexpr α (vq vi: val) :
    pctx_vexpr (Kqi α vi) vq = pe_addr (elem_q vq (VariableLength vi)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.
  Lemma Kqi_vptr α (vq vi: val) :
    pctx_vptr (Kqi α vi) vq = pe_ptr (elem_q vq (VariableLength vi)).
  Proof. by rewrite /pctx_vptr /= S_goffsets_data. Qed.

  (** The view of [*q] split at the runtime index [vi] (consumed), in five ghost steps: the
      struct unfolded ([type_unfold_vplace_tstruct_instr]), its tail leaf as a slice place
      ([type_tstruct_tail_to_slice_instr]), the slice split at [vi]
      ([type_vplace_slice_split_path_instr]) and its right part at [1]
      ([type_vplace_slice_split_const_instr]), the subslice of length [1] as an array
      ([type_vplace_slice_subslice_to_array_instr]). *)
  Notation SpL := (GStructLty S_head true +[OfTy usizet; SliceLty (OfTy i32t)]).

  Lemma box_shr_tail_split ϝ α I (vq vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} ShrLty (OfTy S_ty) α; vi ◁ᵥ usizet]
      (Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip)
      (const +[vq ◁ₗown{16} ShrLty (Spi vi) α])
      (λ post '-[x; i], λ mask π, (Z.to_nat i < length (plast x.1.2.2))%nat ∧
        (px_len (VariableLength vi) 0 = Z.to_nat i → post -[x] mask π)).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (typed_instr_frame_const _ _ _ +[vq ◁ₗown{16} ShrLty (OfTy S_ty) α]
          +[vq ◁ₗown{16} ShrLty SpS α] +[vi ◁ᵥ usizet]);
        apply (type_unfold_vplace_tstruct_instr _ _ _ vq S_head (POwn 16 (PShr α PHole))
          +[usizet] i32t); [done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (typed_instr_frame_const _ _ _ +[vq ◁ₗown{16} ShrLty SpS α]
          +[vq ◁ₗown{16} ShrLty SpL α] +[vi ◁ᵥ usizet]);
        apply (type_tstruct_tail_to_slice_instr _ _ _ vq S_head (POwn 16 (PShr α PHole))
          +[OfTy usizet] i32t); [done|done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_vplace_slice_split_path_instr _ _ _ vq (Kqd α) PHole i32t vi);
          [done|done|solve_typing]|].
      eapply typed_instr_seq; [apply _|
        apply (type_vplace_slice_split_const_instr _ _ _ vq (Kqd α)
          (PConcatR (SliceLty (OfTy i32t)) PHole (VariableLength vi)) i32t 1);
          [done|done|solve_typing]|].
      apply (type_vplace_slice_subslice_to_array_instr _ _ _ vq (Kqd α)
        (PConcatR (SliceLty (OfTy i32t)) (PConcatL PHole (SliceLty (OfTy i32t)) (ConstLength 1))
          (VariableLength vi)) i32t 1); [done|done|solve_typing]. }
    intros post [[[[l bs] [l' [n [ys []]]]] ζ] [i []]] mask π [Hi Hp].
    rewrite /trans_upper /plast /= in Hi |- *. split; [lia|]. intros Hl. rewrite Hl.
    rewrite length_take !length_drop. split_and!; [lia|lia|by apply Hp].
  Qed.

  Lemma box_shr_tail_rindex ϝ α I (vq vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} OfTy (&shr{α} S_ty); vi ◁ᵥ usizet]
      (Seq Skip Skip;; (Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;
        Seq Skip Skip);; !ᶜ{MInt i32} (pe_addr (elem_q vq (VariableLength vi))))
      (λ v, +[v ◁ᵥ i32t; vq ◁ₗown{16} ShrLty (Spi vi) α])
      (λ post '-[x; i], λ mask π, (Z.to_nat i < length (plast x.1.2.2))%nat ∧
        post -[plast x.1.2.2 !!! Z.to_nat i; x] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (typed_instr_frame_const _ _ _ +[vq ◁ₗown{16} OfTy (&shr{α} S_ty)]
          +[vq ◁ₗown{16} ShrLty (OfTy S_ty) α] +[vi ◁ᵥ usizet]);
        apply (type_unfold_vplace_shr_instr _ _ _ vq (POwn 16 PHole) α S_ty); solve_typing|].
      eapply typed_instr_seq; [apply _|apply box_shr_tail_split|].
      rewrite -(Kqi_vexpr α).
      apply (type_read_place_instr _ _ _ vq (Kqi α vi) (OfTy i32t) i32t static);
        [by split|apply _|solve_typing|solve_typing]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl in *. split; [done|]. intros Hl.
    rewrite /px_len in Hl. rewrite Hl hd_take1_drop //.
  Qed.

  Lemma box_shr_tail_rindex_share ϝ α I (vq vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vq ◁ₗown{16} OfTy (&shr{α} S_ty); vi ◁ᵥ usizet]
      (Seq Skip Skip;; (Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;; Seq Skip Skip;;
        Seq Skip Skip);; &ˢ (pe_ptr (elem_q vq (VariableLength vi))))
      (λ v, +[v ◁ᵥ &shr{α} i32t; vq ◁ₗown{16} ShrLty (Spi vi) α])
      (λ post '-[x; i], λ mask π, (Z.to_nat i < length (plast x.1.2.2))%nat ∧
        ∀ l, post -[(l, plast x.1.2.2 !!! Z.to_nat i); x] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply typed_instr_seq; [apply _|
        apply (typed_instr_frame_const _ _ _ +[vq ◁ₗown{16} OfTy (&shr{α} S_ty)]
          +[vq ◁ₗown{16} ShrLty (OfTy S_ty) α] +[vi ◁ᵥ usizet]);
        apply (type_unfold_vplace_shr_instr _ _ _ vq (POwn 16 PHole) α S_ty); solve_typing|].
      eapply typed_instr_seq; [apply _|apply box_shr_tail_split|].
      rewrite -(Kqi_vptr α).
      apply (type_share_place_instr _ _ _ vq (Kqi α vi) α (OfTy i32t) i32t);
        [done|by split|solve_typing|solve_typing]. }
    intros post [x [i []]] mask π [Hi Hp]. simpl in *. split; [done|]. intros Hl.
    rewrite /px_len in Hl. rewrite Hl hd_take1_drop //.
  Qed.

End shr_fat.
