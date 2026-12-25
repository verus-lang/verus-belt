From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  tstruct place_own place_fat place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Place rules at projections through the tail of a struct with a slice tail

[S = struct { len: usize, data: [i32] }] ([examples/tstruct.v]). The projections
[[PjField 1; PjIndex i]] reach [data[i]]: for a box [b: Box<S>] ([vb ◁ₗown{0} OfTy S], an owned
fat position, [pu_tindex_own]) and for a unique borrow [s: &mut S] (the whole referent of the
borrow, at any depth, [pu_tindex_uniq]). One rule each: a read ([type_read_proj_instr]), a write
([type_write_proj_instr]) and a mutable borrow ([type_borrow_proj_instr], of [( *p).data[i]] for
a local [p: &mut S], through the reborrow of the whole referent); below a unique borrow that is
not at the root: [( *b).data[i]] for [b: Box<&mut S>] and [( **w).data[i] = v] for a root
[w: &mut &mut S] (the stepwise conversions of the referent inside a nested unique borrow). At a
box root: [&mut b.data[i]] and [&b.data[i]]
for [b: Box<S>], blocking the whole pointee ([type_borrow_proj_instr], [type_share_proj_instr],
through the whole-pointee reborrow and share at the root of the box) and in place
([type_borrow_proj_unfolded_instr], [type_share_proj_unfolded_instr]). The head field [len]
([pu_hfield_own], [pu_hfield_uniq]): [b.len], [b.len = v], [&mut b.len] for [b: Box<S>]
and [s.len], [s.len = v], [&mut s.len] for [s: &mut S]. Constant tail indices
([[PjField 1; PjConstIndex 2]], [pu_tcindex_own], [pu_tcindex_uniq]): [b.data[2]],
[b.data[2] = v] for [b: Box<S>], [s.data[2]], [s.data[2] = v] for [s: &mut S],
[&mut ( *p).data[2]] for a local [p: &mut S]; below a shared reference (a view, [pj_field] at
[u = true], [pj_cindex_slice]): [s.data[2]] for a root [s: &S] ([type_read_proj_instr],
[prd_shr]) and [( *p).data[2]] for a local [p: &S] ([type_read_proj_instr], [prd_unf] with
[pu_shr]). The elaboration is found by [solve_proj_rd] (reads) and [solve_proj_unf]. *)

Section tstruct_proj.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Local Definition Sₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ i32ₛ]).

  Local Lemma list_match_id {A} (M: list A) : match M with [] => [] | y :: ys => y :: ys end = M.
  Proof. by destruct M. Qed.

  (** The tail context, and the element [data[i]] in it. *)
  Notation Kdi vi := (GPField S_head true +[OfTy usizet]
    (Kidx i32t (VariableLength (of_val vi)) inhabitant PHole) +[]).

  (** The places [len] and [data[px]] of the struct [S] at the place [r]. *)
  Notation len_pl r := (r .[S_len_offset]).
  Notation data_pl r px := (PEElem (PESubL (ConstLength 1)
    (PESubR px (syn_bsize i32ₛ) (r .[S_data_offset; MKLen])))).

  Lemma Kdi_own_vexpr (vb vi: val) :
    pctx_vexpr (pctx_app (POwn 0 PHole) (Kdi vi)) vb =
      pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.
  Lemma Kdi_own_vptr (vb vi: val) :
    pctx_vptr (pctx_app (POwn 0 PHole) (Kdi vi)) vb =
      pe_ptr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi)).
  Proof. by rewrite /pctx_vptr /= S_goffsets_data. Qed.

  (** [b.data[i]] for [b: Box<S>]: a read. *)
  Lemma read_box_tail_index ϝ I (vb vi: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ i32t; vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧
        post -[phd (ptl x.1.2) !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vb (POwn 0 PHole) _ [PjField 1; PjIndex vi] S_ty);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -Kdi_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [i []]] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|].
    intros x1 ->. done.
  Qed.
  (** [b.data[i] = v] for [b: Box<S>]: a write. *)
  Lemma write_box_tail_index ϝ I (vb vv vi: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty; vv ◁ᵥ i32t; vi ◁ᵥ int_ty usize]
      (skips 160 (pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi)) <-{MInt i32} vv)%E)
      (λ _, +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize])
      (λ post '-[x; v; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧
        ∀ fb, post -[((x.1.1.1, fb), -[phd x.1.2; <[Z.to_nat i := v]> (phd (ptl x.1.2))], x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vb vv (POwn 0 PHole) [PjField 1; PjIndex vi] S_ty);
        [solve_proj_unf|apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -Kdi_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [v [i []]]] mask π [Hi Hp]. simpl in *.
    split; [split; [lia|done]|]. intros _ fb _ x1 ->.
    rewrite !list_match_id !take_drop. exact (Hp _).
  Qed.

  Lemma Kdi_uniq_vexpr α (vs vi: val) :
    pctx_vexpr (pctx_app (PUniq α PHole) (Kdi vi)) vs =
      pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (VariableLength vi)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  (** [s.data[i]] for a root [s: &mut S]: a read below the borrow. *)
  Lemma read_uniq_tail_index ϝ α I (vs vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ{α} OfTy S_ty; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1)) ∧
        post -[plast (uniq_bor_current (𝔄:=Sₛ) x.1) !!! Z.to_nat i; x; i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vs (PUniq α PHole) _ [PjField 1; PjIndex vi] S_ty);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -(Kdi_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] [i []]] mask π [Hi Hp]. simpl in *.
    rewrite /plast /= in Hi Hp. split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  (** [s.data[i] = v] for a root [s: &mut S]: a write below the borrow. *)
  Lemma write_uniq_tail_index ϝ α I (vs vv vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty; vv ◁ᵥ i32t; vi ◁ᵥ int_ty usize]
      (skips 160 (pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (VariableLength vi)) <-{MInt i32} vv)%E)
      (λ _, +[vs ◁ₗ{α} OfTy S_ty; vi ◁ᵥ int_ty usize])
      (λ post '-[x; v; i], λ mask π, Z.to_nat i < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1)) ∧
        post -[(uniq_bor_set_current (𝔄:=Sₛ) x.1
          -[phd (uniq_bor_current (𝔄:=Sₛ) x.1);
            <[Z.to_nat i := v]> (plast (uniq_bor_current (𝔄:=Sₛ) x.1))], x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vs vv (PUniq α PHole) [PjField 1; PjIndex vi] S_ty);
        [solve_proj_unf|cbn [pctx_app]; apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -(Kdi_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] [v [i []]]] mask π [Hi Hp]. simpl in *.
    rewrite /plast /= in Hi Hp. split; [split; [lia|done]|]. intros _ fb _ x1 ->.
    rewrite !list_match_id !take_drop. done.
  Qed.
  (** [&mut ( *p).data[i]] for a local [p: &mut S] ([vp ◁ₗown{16} UniqLty (OfTy S) α]): the
      whole referent is reborrowed at [β] (the fat pointer loaded from [p]), and the element of
      the tail of the reborrow is reborrowed ([type_borrow_proj_instr] with [pu_tindex_uniq]). *)
  Lemma borrow_uniq_tail_index ϝ α β I (vp vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; β ⊑ₗ [α]] I
      +[vp ◁ₗown{16} UniqLty (OfTy S_ty) α; vi ◁ᵥ int_ty usize]
      (skips 24 (&ᵘ (pe_ptr (data_pl ((PEAt vp) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} i32t; vp ◁ₗown{16} UniqLty (UniqBlocked S_ty β) α;
        vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π,
        Z.to_nat i < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1.2)) ∧
        ∀ (mw: ~~ (uniq_borₛ Sₛ)) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = uniq_bor_current (𝔄:=Sₛ) x.1.2 →
          uniq_bor_current me = plast (uniq_bor_current (𝔄:=Sₛ) x.1.2) !!! Z.to_nat i →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug (Kdi vi) (UniqBlocked i32t β))
            (uniq_bor_current (𝔄:=Sₛ) x.1.2)
            [(pctx_vpath (pctx_app (PUniq β PHole) (Kdi vi)), uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=Sₛ) (POwn 16 (PUniq α PHole)), uniq_bor_ξi mw)
            :: x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vp (PLocal 16 (PUniq α PHole)) β [PjField 1; PjIndex vi]
        S_ty);
        [solve_proj_unf|done|done|solve_proj_side|
         solve_typing|solve_typing|solve_typing|cbn [pctx_app]; solve_proj_side|solve_typing|
         solve_typing|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|
         simpl; lia]. }
    intros post [[[l0 [[[[[l [n [xs []]]] ξ] d] g'] idx]] ζm] [i []]] mask π [Hi Hp].
    rewrite /plast /= in Hi Hp |- *. split; [split; [lia|done]|].
    intros mw me H1 H2 H3. apply Hp; [done|done|]. by rewrite H3.
  Qed.
  (** [&mut b.data[i]] for [b: Box<S>] ([vb ◁ₗown{0} OfTy S]), blocking the whole pointee: the
      pointee is reborrowed whole at [β] (the fat pointer [b] itself: [type_borrow_place_instr]
      at the root of the box), and the element of the tail of the reborrow is reborrowed
      ([type_borrow_proj_instr] with [pu_tindex_uniq]). *)
  Lemma borrow_box_tail_index ϝ β I (vb vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (skips 24 (&ᵘ (pe_ptr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} i32t; vb ◁ₗown{0} UniqBlocked S_ty β; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧
        ∀ (mw: ~~ (uniq_borₛ Sₛ)) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = x.1.2 →
          uniq_bor_current me = phd (ptl x.1.2) !!! Z.to_nat i →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug (Kdi vi) (UniqBlocked i32t β))
            x.1.2 [(pctx_vpath (pctx_app (PUniq β PHole) (Kdi vi)), uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=Sₛ) (POwn 0 PHole), uniq_bor_ξi mw) :: x.2); i] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vb (POwn 0 PHole) β [PjField 1; PjIndex vi] S_ty);
        [solve_proj_unf|done|done|solve_proj_side|
         solve_typing|solve_typing|solve_typing|cbn [pctx_app]; solve_proj_side|solve_typing|
         solve_typing|solve_typing|
         solve_proj_skips; by rewrite -Kdi_own_vptr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [i []]] mask π [Hi Hp].
    rewrite /plast /= in Hi Hp |- *. split; [split; [lia|done]|].
    intros mw me H1 H2 H3. apply Hp; [done|done|]. by rewrite H3.
  Qed.

  (** The tail context as [pu_tindex_own] builds it (its head fields by [hmap]). *)
  Notation Kdiu vi := (GPField S_head true (hmap (λ _ ty, OfTy ty) (+[usizet]: typel [intₛ usize]))
    (Kidx i32t (VariableLength (of_val vi)) inhabitant PHole) +[]).

  (** The same, leaving the box unfolded ([type_borrow_proj_unfolded_instr]: the element is
      borrowed in place, the tail of the box is the slice place of its elements). *)
  Lemma borrow_box_tail_index_u ϝ β I (vb vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (skips 16 (&ᵘ (pe_ptr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} i32t; vb ◁ₗown{0} pctx_plug (Kdiu vi) (UniqBlocked i32t β)])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧
        ∀ (m1: ~~ (uniq_borₛ i32ₛ)), uniq_bor_current m1 = phd (ptl x.1.2) !!! Z.to_nat i →
          post -[m1; (x.1, (pctx_vpath (POwn 0 (Kdiu vi)), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply (type_borrow_proj_unfolded_instr _ _ _ vb (POwn 0 PHole) [PjField 1; PjIndex vi] S_ty
        _ i32t _ _ _ _ _ β);
        [solve_proj_unf|done|cbn [pctx_app]; apply _|solve_typing|solve_typing|
         solve_typing|solve_proj_skips; by rewrite -Kdi_own_vptr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [i []]] mask π [Hi Hp]. simpl in *.
    split; [split; [lia|done]|]. intros _ m1 Hm1. by apply Hp.
  Qed.

  (** [&b.data[i]] for [b: Box<S>], blocking the whole pointee: the pointee is shared whole at
      [β] ([type_share_place_instr] at the root of the box) and the shared reference
      is projected ([type_share_proj_instr]). *)
  Lemma share_box_tail_index ϝ β I (vb vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (Skip;; &ˢ (pe_ptr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi))))
      (λ v, +[v ◁ᵥ &shr{β} i32t; vb ◁ₗown{0} ShrBlocked (OfTy S_ty) β; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧ ∀ l,
        post -[(l, phd (ptl x.1.2) !!! Z.to_nat i); x; i] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply (type_share_proj_instr _ _ _ vb (POwn 0 PHole) β (OfTy S_ty) (ShrBlocked (OfTy S_ty) β)
        [PjField 1; PjIndex vi] S_ty); [rewrite /S_ty /=; solve_proj_ctx|done|done|
        apply lty_sleaf_ofty; solve_typing|simpl; solve_typing|simpl; solve_typing|
        simpl; solve_typing|simpl; solve_typing|by rewrite -Kdi_own_vptr]. }
    intros post [[[l [n [xs []]]] ζm] [i []]] mask π [Hi Hp]. simpl in *.
    split; [split; [lia|done]|]. apply Hp.
  Qed.

  (** The same, leaving the box unfolded ([type_share_proj_unfolded_instr]). *)
  Lemma share_box_tail_index_u ϝ β I (vb vi: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy S_ty; vi ◁ᵥ int_ty usize]
      (skips 16 (&ˢ (pe_ptr (data_pl ((PEVal vb) .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ &shr{β} i32t; vb ◁ₗown{0} pctx_plug (Kdiu vi) (ShrBlocked (OfTy i32t) β)])
      (λ post '-[x; i], λ mask π, Z.to_nat i < length (phd (ptl x.1.2)) ∧ ∀ l,
        post -[(l, phd (ptl x.1.2) !!! Z.to_nat i); x] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply (type_share_proj_unfolded_instr _ _ _ vb (POwn 0 PHole) [PjField 1; PjIndex vi] S_ty
        _ i32t _ _ _ _ _ β (ShrBlocked (OfTy i32t) β));
        [solve_proj_unf|done|apply lty_sleaf_ofty; solve_typing|solve_typing|
         solve_typing|solve_proj_skips; by rewrite -Kdi_own_vptr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [i []]] mask π [Hi Hp]. simpl in *.
    split; [split; [lia|done]|]. intros _. apply Hp.
  Qed.

  (** [( *b).data[i]] for [b: Box<&mut S>] ([vb ◁ₗown{16} OfTy (&uniq{α} S)]): the tail is
      reached below a unique borrow that is not at the root (the whole referent of the borrow
      stored in the box, [pu_uniq] then [pu_tindex_uniq]). *)
  Lemma read_box_uniq_tail_index ϝ α I (vb vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vb ◁ₗown{16} OfTy (&uniq{α} S_ty); vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32}
        (pe_addr (data_pl ((PEVal vb) .*{uniq_borₛ Sₛ} .*{Sₛ}) (VariableLength vi))))%E)
      (λ v, +[v ◁ᵥ i32t; vb ◁ₗown{16} OfTy (&uniq{α} S_ty); vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π,
        Z.to_nat i < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1.2)) ∧ ∀ v x', post -[v; x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_read_proj_instr _ _ _ vb (POwn 16 PHole) _ [PjDeref; PjField 1; PjIndex vi]
          (&uniq{α} S_ty));
        [solve_proj_rd|apply _|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|simpl; lia]].
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [|done]|].
    - move: Hi. destruct x as [[l0 [[[[[l [n [xs []]]] ξ] d] g'] idx]] ζm]. rewrite /plast /=. lia.
    - intros. apply Hp.
  Qed.

  (** [( **w).data[i] = v] for a root [w: &mut &mut S]: the stepwise conversions of the referent
      of the inner borrow (the struct unfolded, its tail made a slice place, split at [i] and [1])
      inside a nested unique borrow. *)
  Lemma write_uniq_uniq_tail_index ϝ α β I (vw vv vi: val) :
    typed_instr [ϝ ⊑ₑ α; ϝ ⊑ₑ β; α ⊑ₑ β] [ϝ ⊑ₗ []] I
      +[vw ◁ₗ{α} OfTy (&uniq{β} S_ty); vv ◁ᵥ i32t; vi ◁ᵥ int_ty usize]
      (skips 160 (pe_addr (data_pl ((PEVal vw) .*{uniq_borₛ Sₛ} .*{Sₛ}) (VariableLength vi))
        <-{MInt i32} vv)%E)
      (λ _, +[vw ◁ₗ{α} OfTy (&uniq{β} S_ty); vi ◁ᵥ int_ty usize])
      (λ post '-[x; v; i], λ mask π,
        Z.to_nat i < length (plast (uniq_bor_current (𝔄:=Sₛ) (uniq_bor_current (𝔄:=uniq_borₛ Sₛ) x.1))) ∧
        ∀ x', post -[x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_write_proj_instr _ _ _ vw vv (PUniq α PHole) [PjDeref; PjField 1; PjIndex vi]
          (&uniq{β} S_ty));
        [solve_proj_unf|cbn [pctx_app]; apply _|apply resolve_just|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|simpl; lia]].
    intros post [x [v [i []]]] mask π [Hi Hp]. simpl. split; [split; [|done]|].
    - move: Hi. destruct x as [[[[[[l [[[[[l' [n [xs []]]] ξ'] d'] g''] idx']] ξ] d] g'] idx] ζm].
      rewrite /plast /=. lia.
    - intros _ fb _ x1 _. apply Hp.
  Qed.

  (** ** Head fields through the projection rules ([pu_hfield_own], [pu_hfield_uniq]) *)

  (** The head field [len] as [pu_hfield_own]/[pu_hfield_uniq] reach it. *)
  Notation Kl := (GPField S_head true +[] (PHole (𝔅:=intₛ usize)) +[OfTy (slice_ty i32t)]).

  Lemma Kl_own_vexpr (vb: val) :
    pctx_vexpr (pctx_app (POwn 0 PHole) Kl) vb = pe_addr (len_pl ((PEVal vb) .*{Sₛ})).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_len. Qed.
  Lemma Kl_own_vptr (vb: val) :
    pctx_vptr (pctx_app (POwn 0 PHole) Kl) vb = pe_ptr (len_pl ((PEVal vb) .*{Sₛ})).
  Proof. by rewrite /pctx_vptr /= S_goffsets_len. Qed.
  Lemma Kl_uniq_vexpr α (vs: val) :
    pctx_vexpr (pctx_app (PUniq α PHole) Kl) vs = pe_addr (len_pl ((PEVal vs) .*{Sₛ})).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_len. Qed.
  Lemma Kl_uniq_vptr α (vs: val) :
    pctx_vptr (pctx_app (PUniq α PHole) Kl) vs = pe_ptr (len_pl ((PEVal vs) .*{Sₛ})).
  Proof. by rewrite /pctx_vptr /= S_goffsets_len. Qed.

  (** [b.len] for [b: Box<S>]. *)
  Lemma read_box_len ϝ I (vb: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty]
      (skips 48 (!ᶜ{MInt usize} (pe_addr (len_pl ((PEVal vb) .*{Sₛ}))))%E)
      (λ v, +[v ◁ᵥ usizet; vb ◁ₗown{0} OfTy S_ty])
      (λ post '-[x], post -[phd x.1.2; x]).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vb (POwn 0 PHole) _ [PjField 0] S_ty);
        [rewrite /S_ty; solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -Kl_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] []] mask π Hp. simpl in *. split; [done|].
    intros x1 ->. done.
  Qed.

  (** [b.len = v] for [b: Box<S>]. *)
  Lemma write_box_len ϝ I (vb vv: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty; vv ◁ᵥ usizet]
      (skips 160 (pe_addr (len_pl ((PEVal vb) .*{Sₛ})) <-{MInt usize} vv)%E)
      (λ _, +[vb ◁ₗown{0} OfTy S_ty])
      (λ post '-[x; v], λ mask π, ∀ fb,
        post -[((x.1.1.1, list_inserts S_len_offset fb x.1.1.2), -[v; phd (ptl x.1.2)], x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vb vv (POwn 0 PHole) [PjField 0] S_ty);
        [rewrite /S_ty; solve_proj_unf|apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -Kl_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [v []]] mask π Hp. simpl in *.
    split; [done|]. intros _ fb _ x1 ->. rewrite S_goffsets_len /= !Nat.add_0_r. apply Hp.
  Qed.

  (** [&mut b.len] for [b: Box<S>], the box left unfolded ([type_borrow_proj_unfolded_instr]). *)
  Lemma borrow_box_len_u ϝ β I (vb: val) :
    typed_instr [] [ϝ ⊑ₗ []; β ⊑ₗ [ϝ]] I +[vb ◁ₗown{0} OfTy S_ty]
      (skips 16 (&ᵘ (pe_ptr (len_pl ((PEVal vb) .*{Sₛ}))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} usizet; vb ◁ₗown{0} pctx_plug Kl (UniqBlocked usizet β)])
      (λ post '-[x], λ mask π,
        ∀ (m1: ~~ (uniq_borₛ (intₛ usize))), uniq_bor_current m1 = phd x.1.2 →
          post -[m1; (x.1, (pctx_vpath (POwn 0 Kl), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply (type_borrow_proj_unfolded_instr _ _ _ vb (POwn 0 PHole) [PjField 0] S_ty
        _ usizet _ _ _ _ _ β);
        [rewrite /S_ty; solve_proj_unf|done|cbn [pctx_app]; apply _|solve_typing|solve_typing|
         solve_typing|solve_proj_skips; by rewrite -Kl_own_vptr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] []] mask π Hp. simpl in *. split; [done|].
    intros _ m1 Hm. by apply Hp.
  Qed.

  (** [s.len] for a root [s: &mut S]. *)
  Lemma read_uniq_len ϝ α I (vs: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty]
      (skips 48 (!ᶜ{MInt usize} (pe_addr (len_pl ((PEVal vs) .*{Sₛ}))))%E)
      (λ v, +[v ◁ᵥ usizet; vs ◁ₗ{α} OfTy S_ty])
      (λ post '-[x], post -[phd (uniq_bor_current (𝔄:=Sₛ) x.1); x]).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vs (PUniq α PHole) _ [PjField 0] S_ty);
        [rewrite /S_ty; solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -(Kl_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] []] mask π Hp. simpl in *.
    split; [done|]. intros x1 ->. done.
  Qed.

  (** [s.len = v] for a root [s: &mut S]. *)
  Lemma write_uniq_len ϝ α I (vs vv: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty; vv ◁ᵥ usizet]
      (skips 160 (pe_addr (len_pl ((PEVal vs) .*{Sₛ})) <-{MInt usize} vv)%E)
      (λ _, +[vs ◁ₗ{α} OfTy S_ty])
      (λ post '-[x; v], post -[(uniq_bor_set_current (𝔄:=Sₛ) x.1
          -[v; plast (uniq_bor_current (𝔄:=Sₛ) x.1)], x.2)]).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vs vv (PUniq α PHole) [PjField 0] S_ty);
        [rewrite /S_ty; solve_proj_unf|cbn [pctx_app]; apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -(Kl_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] [v []]] mask π Hp. simpl in *.
    split; [done|]. intros _ fb _ x1 ->. done.
  Qed.

  (** [&mut s.len] for a root [s: &mut S], the referent left unfolded. *)
  Lemma borrow_uniq_len_u ϝ α β I (vs: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; β ⊑ₗ [α]] I +[vs ◁ₗ{α} OfTy S_ty]
      (skips 16 (&ᵘ (pe_ptr (len_pl ((PEVal vs) .*{Sₛ}))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} usizet; vs ◁ₗ{α} pctx_plug Kl (UniqBlocked usizet β)])
      (λ post '-[x], λ mask π,
        ∀ (m1: ~~ (uniq_borₛ (intₛ usize))), uniq_bor_current m1 = phd (uniq_bor_current (𝔄:=Sₛ) x.1) →
          post -[m1; (x.1, (pctx_vpath (PUniq α Kl), uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_impl; last first.
    { eapply (type_borrow_proj_unfolded_instr _ _ _ vs (PUniq α PHole) [PjField 0] S_ty
        _ usizet _ _ _ _ _ β);
        [rewrite /S_ty; solve_proj_unf|done|cbn [pctx_app]; apply _|solve_typing|solve_typing|
         solve_typing|solve_proj_skips; by rewrite -(Kl_uniq_vptr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] []] mask π Hp. simpl in *.
    split; [done|]. intros _ m1 Hm. by apply Hp.
  Qed.

  (** ** Constant tail indices ([pu_tcindex_own], [pu_tcindex_uniq]; a view below a shared
      reference, [pj_field] at [u = true] and [pj_cindex_slice]) *)

  (** The tail context, and the element [data[2]] in it. *)
  Notation Kd2 := (GPField S_head true +[OfTy usizet]
    (Kidx i32t (ConstLength 2) inhabitant PHole) +[]).

  Lemma Kd2_own_vexpr (vb: val) :
    pctx_vexpr (pctx_app (POwn 0 PHole) Kd2) vb = pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (ConstLength 2)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  Lemma Kd2_uniq_vexpr α (vs: val) :
    pctx_vexpr (pctx_app (PUniq α PHole) Kd2) vs = pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (ConstLength 2)).
  Proof. by rewrite /pctx_vexpr /= S_goffsets_data. Qed.

  (** [b.data[2]] for [b: Box<S>]: a read. *)
  Lemma read_box_tail_cindex ϝ I (vb: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (ConstLength 2))))%E)
      (λ v, +[v ◁ᵥ i32t; vb ◁ₗown{0} OfTy S_ty])
      (λ post '-[x], λ mask π, 2 < length (phd (ptl x.1.2)) ∧
        post -[phd (ptl x.1.2) !!! 2%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vb (POwn 0 PHole) _ [PjField 1; PjConstIndex 2] S_ty);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -Kd2_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] []] mask π [Hi Hp]. simpl in *. split; [split; [lia|done]|].
    intros x1 ->. done.
  Qed.

  (** [b.data[2] = v] for [b: Box<S>]: a write. *)
  Lemma write_box_tail_cindex ϝ I (vb vv: val) :
    typed_instr [] [ϝ ⊑ₗ []] I +[vb ◁ₗown{0} OfTy S_ty; vv ◁ᵥ i32t]
      (skips 160 (pe_addr (data_pl ((PEVal vb) .*{Sₛ}) (ConstLength 2)) <-{MInt i32} vv)%E)
      (λ _, +[vb ◁ₗown{0} OfTy S_ty])
      (λ post '-[x; v], λ mask π, 2 < length (phd (ptl x.1.2)) ∧
        ∀ fb, post -[((x.1.1.1, list_inserts (S_data_offset + 2 * syn_bsize i32ₛ) fb x.1.1.2),
          -[phd x.1.2; <[2%nat := v]> (phd (ptl x.1.2))], x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vb vv (POwn 0 PHole) [PjField 1; PjConstIndex 2] S_ty);
        [solve_proj_unf|apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -Kd2_own_vexpr|simpl; lia]. }
    intros post [[[l [n [xs []]]] ζm] [v []]] mask π [Hi Hp]. simpl in *.
    split; [split; [lia|done]|]. intros _ fb _ x1 ->.
    rewrite S_goffsets_data /= Nat.add_0_r !list_match_id !take_drop. apply Hp.
  Qed.

  (** [s.data[2]] for a root [s: &mut S]: a read below the borrow. *)
  Lemma read_uniq_tail_cindex ϝ α I (vs: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (ConstLength 2))))%E)
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ{α} OfTy S_ty])
      (λ post '-[x], λ mask π, 2 < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1)) ∧
        post -[plast (uniq_bor_current (𝔄:=Sₛ) x.1) !!! 2%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vs (PUniq α PHole) _ [PjField 1; PjConstIndex 2] S_ty);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; by rewrite -(Kd2_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] []] mask π [Hi Hp]. simpl in *.
    rewrite /plast /= in Hi Hp. split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  (** [s.data[2] = v] for a root [s: &mut S]: a write below the borrow. *)
  Lemma write_uniq_tail_cindex ϝ α I (vs vv: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy S_ty; vv ◁ᵥ i32t]
      (skips 160 (pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (ConstLength 2)) <-{MInt i32} vv)%E)
      (λ _, +[vs ◁ₗ{α} OfTy S_ty])
      (λ post '-[x; v], λ mask π, 2 < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1)) ∧
        post -[(uniq_bor_set_current (𝔄:=Sₛ) x.1
          -[phd (uniq_bor_current (𝔄:=Sₛ) x.1);
            <[2%nat := v]> (plast (uniq_bor_current (𝔄:=Sₛ) x.1))], x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vs vv (PUniq α PHole) [PjField 1; PjConstIndex 2] S_ty);
        [solve_proj_unf|cbn [pctx_app]; apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite -(Kd2_uniq_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] [v []]] mask π [Hi Hp]. simpl in *.
    rewrite /plast /= in Hi Hp. split; [split; [lia|done]|]. intros _ fb _ x1 ->.
    rewrite !list_match_id !take_drop. done.
  Qed.

  (** [&mut ( *p).data[2]] for a local [p: &mut S]: the whole referent reborrowed at [β], the
      element of the tail of the reborrow reborrowed ([type_borrow_proj_instr] with
      [pu_tcindex_uniq]). *)
  Lemma borrow_uniq_tail_cindex ϝ α β I (vp: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []; β ⊑ₗ [α]] I +[vp ◁ₗown{16} UniqLty (OfTy S_ty) α]
      (skips 24 (&ᵘ (pe_ptr (data_pl ((PEAt vp) .*{Sₛ}) (ConstLength 2))))%E)
      (λ v, +[v ◁ᵥ &uniq{β} i32t; vp ◁ₗown{16} UniqLty (UniqBlocked S_ty β) α])
      (λ post '-[x], λ mask π,
        2 < length (plast (uniq_bor_current (𝔄:=Sₛ) x.1.2)) ∧
        ∀ (mw: ~~ (uniq_borₛ Sₛ)) (me: ~~ (uniq_borₛ i32ₛ)),
          uniq_bor_current mw = uniq_bor_current (𝔄:=Sₛ) x.1.2 →
          uniq_bor_current me = plast (uniq_bor_current (𝔄:=Sₛ) x.1.2) !!! 2%nat →
          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug Kd2 (UniqBlocked i32t β))
            (uniq_bor_current (𝔄:=Sₛ) x.1.2)
            [(pctx_vpath (pctx_app (PUniq β PHole) Kd2), uniq_bor_ξi me)] []) π →
          post -[me; (x.1, (pctx_vpath (𝔅:=Sₛ) (POwn 16 (PUniq α PHole)), uniq_bor_ξi mw)
            :: x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_borrow_proj_instr _ _ _ vp (PLocal 16 (PUniq α PHole)) β [PjField 1; PjConstIndex 2]
        S_ty);
        [solve_proj_unf|done|done|solve_proj_side|
         solve_typing|solve_typing|solve_typing|cbn [pctx_app]; solve_proj_side|solve_typing|
         solve_typing|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|simpl; lia]. }
    intros post [[[l0 [[[[[l [n [xs []]]] ξ] d] g'] idx]] ζm] []] mask π [Hi Hp].
    rewrite /plast /= in Hi Hp |- *. split; [split; [lia|done]|].
    intros mw me H1 H2 H3. apply Hp; [done|done|]. by rewrite H3.
  Qed.

  (** [s.data[2]] for a shared reference [s: &S] at the root of a view ([vs ◁ₗ ShrLty (OfTy S)
      β]): the leaf below the reference is shared again at [β] (it does not change), the view of
      the new reference is changed at once to the struct with its tail split at [2] and [1]
      ([pj_field] at [u = true], [pj_cindex_slice]), and the element is read
      ([type_read_proj_instr], [prd_shr]). *)
  Lemma read_shr_tail_cindex ϝ β I (vs: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vs ◁ₗ ShrLty (OfTy S_ty) β]
      (Skip;; !ᶜ{MInt i32} (pe_addr (data_pl ((PEVal vs) .*{Sₛ}) (ConstLength 2))))
      (λ v, +[v ◁ᵥ i32t; vs ◁ₗ ShrLty (OfTy S_ty) β])
      (λ post '-[x], λ mask π, 2 < length (plast x.1.2) ∧ post -[plast x.1.2 !!! 2%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vs (PShr β PHole) _ [PjField 1; PjConstIndex 2] S_ty);
        [rewrite /S_ty /=; solve_proj_rd|apply _|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|rewrite /lty_num_skips /=; lia]. }
    intros post [[[l [n [xs []]]] ζm] []] mask π [Hi Hp]. simpl in *. rewrite /plast /= in Hi Hp |- *.
    split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

  (** [( *p).data[2]] for a local [p: &S] ([vp ◁ₗown{16} OfTy (&shr{β} S)]): a read below the
      reference ([type_read_proj_instr], [prd_unf] with [pu_shr]; the rest of the projections
      is a view). *)
  Lemma read_local_shr_tail_cindex ϝ β I (vp: val) :
    typed_instr [ϝ ⊑ₑ β] [ϝ ⊑ₗ []] I +[vp ◁ₗown{16} OfTy (&shr{β} S_ty)]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (data_pl ((PEAt vp) .*{Sₛ}) (ConstLength 2))))%E)
      (λ v, +[v ◁ᵥ i32t; vp ◁ₗown{16} OfTy (&shr{β} S_ty)])
      (λ post '-[x], λ mask π, 2 < length (plast x.1.2.2) ∧
        post -[plast x.1.2.2 !!! 2%nat; x] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_read_proj_instr _ _ _ vp (PLocal 16 PHole) _ [PjDeref; PjField 1; PjConstIndex 2]
        (&shr{β} S_ty));
        [rewrite /S_ty /=; solve_proj_rd|apply _|solve_typing|
         solve_proj_skips; by rewrite /proj_place /= S_goffsets_data|simpl; lia]. }
    intros post [[[l [l' [n [xs []]]]] ζm] []] mask π [Hi Hp]. simpl in *. rewrite /plast /= in Hi Hp |- *.
    split; [split; [lia|done]|]. intros x1 ->. done.
  Qed.

End tstruct_proj.
