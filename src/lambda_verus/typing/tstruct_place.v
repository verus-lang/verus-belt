(** * The place of a struct with a slice tail

  [tstruct_place L tyl ty]: the place of the head fields of [S = tstruct_ty L (tyl h++ +[slice_ty
  ty])] and of the slice place of its tail ([design_docs/layout-meta-and-slices.md],
  §13.4). A box of [S] is made such a place stepwise ([place_fat.v]): a place at the root
  ([tctx_own_to_oplace_gen]), the leaf unfolded at its fat position ([tctx_unfold_oplace_tstruct]),
  and the tail leaf made the slice place of its elements
  ([tctx_oplace_tstruct_tail_to_slice]); a unique borrow of [S] likewise
  ([type_uniq_to_vplace_instr], [type_unfold_vplace_tstruct_instr],
  [type_tstruct_tail_to_slice_instr]).

  The generic place rules then reach a head field at the hole of [POwn n (GPField L true
  lb PHole (SliceLty (OfTy ty) +:: +[]))] (address [UnOp ThinPtrOp p +ₗ #o]), and the elements of the tail
  below the slice steps of the tail, at [POwn n (GPField L true (hmap OfTy tyl) Ks +[])]:
  the slice place of the tail is split by the rules of [place_slice.v] at the hole
  [GPField L true _ PHole +[]]. *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath vplace place_own place_slice slice tstruct_ty
  slice_own_place.
From lrust.typing Require Import type_context programs lft_contexts uniq_util own bytes_layout value_ctx int freeable_util.
From lrust.lifetime Require Import lifetime_full.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** The place of a struct with a slice tail: its head fields, and the slice place of its
    tail. *)
Notation tstruct_place L tyl ty :=
  (GStructLty L true (hmap (λ _ ty', OfTy ty') tyl h++ +[SliceLty (OfTy ty)])).
