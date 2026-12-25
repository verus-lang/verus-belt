From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type programs cont int value_ctx own shr_bor uniq_bor slice
  tstruct place_own place_fat place_proj_rules.
From lrust.typing Require Import uniq_util tyapply.
From lrust.typing.examples Require Import tstruct.
From lrust.lang Require Import lang notation.
Set Default Proof Using "Type".

(** * A box unfolded in the unsized tail of a struct inside the region of a unique borrow

[struct B { len: usize, data: [Box<i32>] }] (the head of [S] of [examples/tstruct.v]).
[write_uniq_tail_box]: [*s.data[2] = v] for a root [s: &mut B], by the projections
[[PjField 1; PjConstIndex 2; PjDeref]] ([type_write_proj_instr]): the tail element at a constant
index below the borrow ([pu_tcindex_uniq]), its box unfolded there ([pu_own]), the write of the
pointee, and the folds back. The tail is read at the size of its value, so the box node in it
has its kid in the byte tree of the region ([design_docs/box-bytes.md], §14–§15). The folded box
has the bytes [fb] of the new pointee value inserted over its old bytes. *)

Section tail_box.
  Context `{!typeG Σ}.

  Notation i32t := (int_ty i32).
  Notation i32ₛ := (intₛ i32).
  Notation usizet := (int_ty usize).
  Notation bi32t := (own_ty 4 i32t).
  Local Definition Bₛ := tstructₛ S_head ([intₛ usize] ++ [sliceₛ (boxₛ i32ₛ)]).
  Local Definition B_ty : type Bₛ := tstruct_ty S_head (+[usizet] h++ +[slice_ty bi32t]).
  Local Definition B_data_offset : nat := tstruct_toffset S_head [intₛ usize] (syn_align (boxₛ i32ₛ)).

  Lemma B_goffsets_data : tstruct_goffsets S_head [intₛ usize; sliceₛ (boxₛ i32ₛ)] PMThin !! 1%nat = Some B_data_offset.
  Proof.
    change [intₛ usize; sliceₛ (boxₛ i32ₛ)] with ([intₛ usize] ++ [sliceₛ (boxₛ i32ₛ)]).
    rewrite tstruct_goffsets_snoc lookup_app_r length_tstruct_offsets //.
  Qed.

  (** [( *s).data[2]] and its pointee. *)
  Notation Kd2 := (GPField S_head true +[OfTy usizet]
    (Kidx bi32t (ConstLength 2) inhabitant (POwn 4 PHole)) +[]).

  (** The place [( *s).data[2]]: the pointee of the box at the index [2] of the tail of the
      referent of [s] (the first element of [( *s).data[2..]]). *)
  Notation d2 s := ((PEElem (PESubL (ConstLength 1) (PESubR (ConstLength 2) (syn_bsize (boxₛ i32ₛ))
    ((PEVal s) .*{Bₛ} .[B_data_offset; MKLen])))) .*{i32ₛ}).

  Lemma Kd2_vexpr α (vs: val) :
    pctx_vexpr (pctx_app (PUniq α PHole) Kd2) vs = pe_addr (d2 vs).
  Proof. by rewrite /pctx_vexpr /= B_goffsets_data. Qed.

  Lemma write_uniq_tail_box ϝ α I (vs vv: val) :
    typed_instr [ϝ ⊑ₑ α] [ϝ ⊑ₗ []] I +[vs ◁ₗ{α} OfTy B_ty; vv ◁ᵥ i32t]
      (skips 160 (pe_addr (d2 vs) <-{MInt i32} vv)%E)
      (λ _, +[vs ◁ₗ{α} OfTy B_ty])
      (λ post '-[x; v], λ mask π, 2 < length (plast (uniq_bor_current (𝔄:=Bₛ) x.1)) ∧
        ∀ fb, syn_vfbytes_ok v fb →
        post -[(uniq_bor_set_current (𝔄:=Bₛ) x.1
          -[phd (uniq_bor_current (𝔄:=Bₛ) x.1);
            <[2%nat := ((bx_thin_ptr (plast (uniq_bor_current (𝔄:=Bₛ) x.1) !!! 2%nat),
              list_inserts 0 fb (bx_fbs (plast (uniq_bor_current (𝔄:=Bₛ) x.1) !!! 2%nat))), v)]>
              (plast (uniq_bor_current (𝔄:=Bₛ) x.1))], x.2)] mask π).
  Proof.
    eapply typed_instr_tr_eq.
    { eapply (type_write_proj_instr _ _ _ vs vv (PUniq α PHole) [PjField 1; PjConstIndex 2; PjDeref] B_ty);
        [solve_proj_unf|cbn [pctx_app]; apply _|apply resolve_just|solve_typing|solve_proj_skips; by rewrite pe_addr_proj_place (Kd2_vexpr α)|simpl; lia]. }
    intros post [[[[[[[l [n [xs []]]] ξ] d] g'] idx] ζm] [v []]] mask π [Hi Hp]. simpl in *.
    rewrite /plast /= in Hi Hp. split; [split; [lia|done]|]. intros _ fb [Hfb _] ? ->.
    destruct xs as [|x0 [|x1 [|[[l2 bs2] y2] xs]]]; simpl in Hi; [lia..|].
    simpl in *. by apply Hp.
  Qed.
End tail_box.
