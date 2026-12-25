From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor array slice
  place_own place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * Slice steps at any depth below unique borrows ([design_docs/rule-simplification.md])

The referent of a unique borrow is folded back for its lender with slice places at any depth
and with nested unique borrows whose referents are slice places ([lty_uok]), so the projection
rules ([type_read_proj_instr], [type_write_proj_instr], [type_borrow_proj_instr]) reach the
elements of arrays below unique borrows at any depth ([pu_index_uarr]):
- [( *w).f[i]] (read and write) and [( *w)[i][j]] for a root [w: &mut _] (slice steps below a
  field or another slice step of the referent);
- [( **w)[i] = v] for a root [w: &mut &mut [i32; 3]] (the array is the whole referent of a
  nested unique borrow: two unique borrows on the path);
- [( *p).f[i]] for [p: &mut S] stored in a place (a box), and [&mut ( *p).f[i]] for a local
  [p: &mut S] ([type_borrow_proj_instr]).
The specifications are weakened to the facts of interest ([typed_instr_tr_impl]). *)

Section uniq_deep_proj.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Local Definition At := array_ty 3 i32t.
  Local Definition Aₛ := arrayₛ 3 i32ₛ.
  Local Definition AAt := array_ty 3 At.
  Local Definition Sl : syn_typel := [i32ₛ; Aₛ].
  Local Definition SL := c_layout [MInt i32; array_mty (MInt i32) 3].
  Notation St := (struct_ty SL +[i32t; At]).
  Local Notation Sₛ := (structₛ SL Sl).

  (** The place [p[i]] of the element at the index [i] of the array (of [n] elements of type [𝔄])
      at the place [p] (the first element of [p[i..]]); [p.f[i]] for a place [p] of type [S]. *)
  Notation idx 𝔄 n p i := (PEElem (PESubL (ConstLength 1)
    (PESubR (VariableLength i) (syn_bsize 𝔄) (PEUnsize n p)))).
  Notation fidx p i := (idx i32ₛ 3 (p .[struct_offset SL Sl 1]) i).

  (** [( *w).f[i]] for a root [w: &mut S], [S { a: i32, f: [i32; 3] }] (the slice step is
      below a field of the referent). *)
  Lemma read_uniq_field_index ϝ α I (vw vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vw ◁ₗ{α} OfTy St; vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (fidx ((PEVal vw) .*{Sₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ i32t; vw ◁ₗ{α} OfTy St; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧ ∀ v x', post -[v; x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_read_proj_instr _ _ _ vw (PUniq α PHole) _ [PjField 1; PjIndex vi] St);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]].
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|]. intros. apply Hp.
  Qed.

  (** [( *w).f[i] = v]. *)
  Lemma write_uniq_field_index ϝ α I (vw vv vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vw ◁ₗ{α} OfTy St; vv ◁ᵥ i32t; vi ◁ᵥ int_ty usize]
      (skips 160 (pe_addr (fidx ((PEVal vw) .*{Sₛ}) vi) <-{MInt i32} vv)%E)
      (λ _, +[vw ◁ₗ{α} OfTy St; vi ◁ᵥ int_ty usize])
      (λ post '-[x; v; i], λ mask π, Z.to_nat i < 3 ∧ ∀ x', post -[x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_write_proj_instr _ _ _ vw vv (PUniq α PHole) [PjField 1; PjIndex vi] St);
        [solve_proj_unf|done|apply resolve_just|solve_typing|solve_proj_skips; done|simpl; lia]].
    intros post [x [v [i []]]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros _ fb _ x1 _. apply Hp.
  Qed.

  (** [( *w)[i][j]] for a root [w: &mut [[i32; 3]; 3]] (two slice steps below the borrow). *)
  Lemma read_uniq_index_index ϝ α I (vw vi vj: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vw ◁ₗ{α} OfTy AAt; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32}
          (pe_addr (idx i32ₛ 3 (idx Aₛ 3 ((PEVal vw) .*{arrayₛ 3 Aₛ}) vi) vj)))%E)
      (λ v, +[v ◁ᵥ i32t; vw ◁ₗ{α} OfTy AAt; vi ◁ᵥ int_ty usize; vj ◁ᵥ int_ty usize])
      (λ post '-[x; i; j], λ mask π, Z.to_nat i < 3 ∧ Z.to_nat j < 3 ∧ ∀ v x', post -[v; x'; i; j] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_read_proj_instr _ _ _ vw (PUniq α PHole) _ [PjIndex vi; PjIndex vj] AAt);
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]].
    intros post [x [i [j []]]] mask π (Hi & Hj & Hp). simpl. split; [split; [lia|split; [lia|done]]|].
    intros. apply Hp.
  Qed.

  (** [( **w)[i] = v] for a root [w: &mut &mut [i32; 3]] (the array is the whole referent of a
      unique borrow below another one). *)
  Lemma write_uniq_uniq_index ϝ α β I (vw vv vi: val) :
    typed_instr [ϝ ⊑ₑ α; ϝ ⊑ₑ β; α ⊑ₑ β] [ϝ ⊑ₗ []] I
      +[vw ◁ₗ{α} OfTy (&uniq{β} At); vv ◁ᵥ i32t; vi ◁ᵥ int_ty usize]
      (skips 160 (pe_addr (idx i32ₛ 3 ((PEVal vw) .*{uniq_borₛ Aₛ} .*{Aₛ}) vi)
          <-{MInt i32} vv)%E)
      (λ _, +[vw ◁ₗ{α} OfTy (&uniq{β} At); vi ◁ᵥ int_ty usize])
      (λ post '-[x; v; i], λ mask π, Z.to_nat i < 3 ∧ ∀ x', post -[x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_write_proj_instr _ _ _ vw vv (PUniq α PHole) [PjDeref; PjIndex vi] (&uniq{β} At));
        [solve_proj_unf|done|apply resolve_just|solve_typing|solve_proj_skips; done|simpl; lia]].
    intros post [x [v [i []]]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|].
    intros _ fb _ x1 _. apply Hp.
  Qed.

  (** [( *p).f[i]] for [p: &mut S] stored in a box ([x: Box<&mut S>], [x ◁ₗown{8} OfTy (&uniq{α} St)]). *)
  Lemma read_box_uniq_field_index ϝ α I (vx vi: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vx ◁ₗown{8} OfTy (&uniq{α} St); vi ◁ᵥ int_ty usize]
      (skips 48 (!ᶜ{MInt i32} (pe_addr (fidx ((PEVal vx) .*{uniq_borₛ Sₛ} .*{Sₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ i32t; vx ◁ₗown{8} OfTy (&uniq{α} St); vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧ ∀ v x', post -[v; x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_read_proj_instr _ _ _ vx (POwn 8 PHole) _ [PjDeref; PjField 1; PjIndex vi]
          (&uniq{α} St));
        [solve_proj_rd|apply _|solve_typing|solve_proj_skips; done|simpl; lia]].
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|]. intros. apply Hp.
  Qed.

  (** [&mut ( *p).f[i]] for a local [p: &mut S] ([p ◁ₗown{8} UniqLty (OfTy St) κ]), blocking the
      whole struct: it is reborrowed at [α], and the reborrow reborrowed at [.f[i]] (the slice
      step is below a field of the referent of the reborrow). *)
  Lemma borrow_uniq_field_index ϝ κ α I (vp vi: val) :
    typed_instr [ϝ ⊑ₑ κ] [ϝ ⊑ₗ []; α ⊑ₗ [ϝ]] I
      +[vp ◁ₗown{8} UniqLty (OfTy St) κ; vi ◁ᵥ int_ty usize]
      (skips 24 (&ᵘ (pe_ptr (fidx ((PEAt vp) .*{Sₛ}) vi)))%E)
      (λ v, +[v ◁ᵥ &uniq{α} i32t; vp ◁ₗown{8} UniqLty (UniqBlocked St α) κ; vi ◁ᵥ int_ty usize])
      (λ post '-[x; i], λ mask π, Z.to_nat i < 3 ∧ ∀ me x', post -[me; x'; i] mask π).
  Proof.
    eapply typed_instr_tr_impl;
      [|eapply (type_borrow_proj_instr _ _ _ vp (PLocal 8 (PUniq κ PHole)) α [PjField 1; PjIndex vi] St);
        [solve_proj_unf|done|done|solve_proj_side|solve_typing|solve_typing|
         solve_typing|solve_proj_side|solve_typing|solve_typing|solve_typing|solve_proj_skips; done|
         simpl; lia]].
    intros post [x [i []]] mask π [Hi Hp]. simpl. split; [split; [lia|done]|]. intros. apply Hp.
  Qed.
End uniq_deep_proj.
