(** * Places rooted at an owned location

  This file adds the rules for place elements rooted at an _owned_ location, i.e. the pointee of an owned pointer
  [own_ty n] (a [Box], or a stack slot holding a local variable): [p ◁ₗown{n} lt]
  says that [p] is an owned pointer whose pointee has the place type [lt], in [Owned 1]
  mode (one later for the ghost parts, as in [own_ty]; so the conversions
  [tctx_own_to_oplace], [tctx_oplace_to_own] are inclusions). Its value is a pair of
  the value of the owned pointer [(l, x₀)] and a blocking map [ζm] ([vplace.v]:
  [p ◁ₗown{n} lt] is [p ◁ₗ OwnPtrLty n lt]):
  the refinement of the place is [lty_rfn lt x₀ ζm []].

  There is no outer borrow: blocking a leaf (a mutable borrow of a subplace at some
  lifetime [α], [type_borrow_place_instr] of [place_puniq.v]) leaves in the place the inheritance of the
  new borrow (pending ownership, [uniq_blocked_owned]), which is fired when [α] has ended
  ([unblock_tctx_oplace]). A leaf can be read (copied, [type_read_place_instr] of
  [place_read.v]), moved
  out (leaving it moved-out, [Moved ty], [type_move_place_instr], the place move along
  any owned path of fields, sum payloads and owned pointers, and also in the contents of an
  opened node below unique borrows, [PctxMovable]) and written
  ([type_write_place_instr] of [place_write.v], which also re-initializes a moved-out or
  an uninitialized leaf; a strong write of an uninitialized leaf retypes the place context,
  [pctx_retype]). A place whose leaves are moved-out is made uninitialized again by
  [type_uninit_oplace_instr] ([place_resolve.v]). An owned pointer below other owned pointers (two or more
  laters deep) is unfolded by an instruction. The leaf
  operations are at any path
  (the address is computed by [pctx_expr], one load per owned pointer above the
  leaf). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc pctx_xacc vplace.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util gcont pctx_tree pctx_retype bmask_plug gmb_cells bytes_exact.
From lrust.lifetime Require Import lifetime_full.
From lrust.prophecy Require Import pbrel.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(** * Writing the bytes of a hole above it *)

Section pctx_bset_set.
  Context `{!typeG Σ}.

  Lemma parray_set_indep {A} {F: A → Type} {X} n (xs xs': plist F (replicate n X)) ys :
    length ys = n → parray_set n xs ys = parray_set n xs' ys.
  Proof.
    revert xs xs' ys. induction n as [|n IH]; intros xs xs' ys Hl; [by destruct xs, xs'|].
    destruct ys as [|y ys]; [done|]. simpl in Hl. cbn. f_equal. apply IH. lia.
  Qed.

  Lemma pctx_hole_offset_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y :
    pctx_in K x → syn_pmeta y = syn_pmeta (pctx_get K x) →
    pctx_hole_offset K (pctx_set K x y) = pctx_hole_offset K x.
  Proof.
    induction K in x, y |- *; intros Hin Hy;
      [|cbn [pctx_hole_offset]; rewrite (pctx_set_pmeta _ x y Hin Hy)|..];
      simpl in Hin, Hy |- *; try done.
    - by rewrite papp_sepr /= IHK.
    - rewrite /psum_proj_or psum_proj_pinj /=. rewrite /psum_proj_or in Hin Hy.
      destruct (psum_proj i x); [|done]. by rewrite IHK.
    - destruct Hin as (_ & Hk & Hs & _ & Hin). rewrite length_set_take_drop // take_app_length' ?IHK //.
      rewrite pctx_set_length // length_take. lia.
    - destruct Hin as (_ & Hk & _ & Hs & Hin). rewrite length_take_set_drop // drop_app_length' ?IHK //.
      rewrite length_take. lia.
    - destruct Hin as [_ Hin]. by rewrite IHK.
    - destruct Hin as [Hs Hin]. rewrite array_to_list_parray parray_to_list_set ?IHK //.
      by rewrite pctx_set_length // length_array_to_list.
    - destruct Hin as (_ & Hin). rewrite union_get_put. rewrite /union_get in Hin Hy |- *.
      destruct (x.2 -!! i); [|done]. by rewrite IHK.
    - by apply IHK.
    - destruct Hin as [Hl Hin].
      by rewrite take_pad_eq ?length_array_to_list // parray_set_array_to_list IHK.
    - destruct Hin as (_ & Hk & Hin). by rewrite nth_list_insert // IHK.
  Qed.

  Lemma pctx_in_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) x o fb :
    pctx_in K x → pctx_in K (pctx_bset K x o fb).
  Proof.
    induction K in x |- *; simpl; try done.
    - intros. rewrite papp_sepr /=. by apply IHK.
    - intros. by apply IHK.
    - destruct (psum_proj _ x); [|done]. intros. rewrite psum_proj_pinj. by apply IHK.
    - intros. rewrite uniq_bor_current_set. by apply IHK.
    - intros. rewrite uniq_bor_current_set. by apply IHK.
    - intros (Hp & Hk & Hs & Hl & Hin). px_len_fix. rewrite take_concat_bset.
      split_and!; try done. by apply IHK.
    - intros (Hp & Hk & Hl & Hs & Hin). px_len_fix. rewrite drop_concat_bset.
      split_and!; try done. by apply IHK.
    - destruct x as [|z zs]; [done|]. intros [Hl Hin]. split; [done|]. by apply IHK.
    - intros [Hs Hin]. split; [done|].
      rewrite array_to_list_parray parray_to_list_set; [by apply IHK|].
      by rewrite pctx_bset_length length_array_to_list.
    - intros (Hp & Hin). destruct (x.2 -!! _) as [z|] eqn:Hz; [|done].
      split.
      + rewrite -Hp. exact (upat_p_union_put _ x _ (mk_is_Some _ _ Hz)).
      + rewrite /= (pset_lookup (F:=λ 𝔄, option (~~𝔄))). by apply IHK.
    - intros. by apply IHK.
    - intros [Hl Hin]. rewrite decide_True // length_array_to_list parray_set_array_to_list.
      split; [done|by apply IHK].
    - intros (Hp & Hk & Hin). rewrite length_insert nth_list_insert //.
      split_and!; [done|done|by apply IHK].
  Qed.

  (** Writing bytes above the hole commutes with setting the hole. *)
  (** Writing back the bytes recorded above the hole, which agree with those of the hole,
      changes nothing. *)
  Lemma pctx_bset_bget_agree {𝔅 𝔄} (K: pctx 𝔅 𝔄) (x: ~~𝔄) B :
    pctx_bagree K x B → pctx_bset K x 0 (default [] (pctx_bget K (length B) x)) = x.
  Proof.
    intros (H1 & H2 & H3). destruct (pctx_bget K (length B) x) as [fb|] eqn:E; simpl.
    - by rewrite (H3 fb eq_refl).
    - rewrite (H2 0 []); [exact H1|simpl; lia].
  Qed.

  Lemma pctx_bset_set {𝔅 𝔄} (K: pctx 𝔅 𝔄) x y o fb :
    pctx_in K x → syn_pmeta y = syn_pmeta (pctx_get K x) →
    pctx_bset K (pctx_set K x y) o fb = pctx_set K (pctx_bset K x o fb) y.
  Proof.
    induction K in x, y |- *; simpl; try done.
    - intros. by rewrite !papp_sepl !papp_sepr /= IHK.
    - intros. by rewrite pctx_hole_offset_set // IHK.
    - rewrite /psum_proj_or. destruct (psum_proj i x) as [z|] eqn:Hz; [|done]. intros Hin Hy.
      by rewrite !psum_proj_pinj IHK.
    - intros. by rewrite !uniq_bor_current_set IHK // /uniq_bor_set_current; destruct x as [[[[[??]?]?]?]?].
    - intros. by rewrite !uniq_bor_current_set IHK // /uniq_bor_set_current; destruct x as [[[[[??]?]?]?]?].
    - intros (_ & Hk & Hs & _ & Hin) Hy. px_len_fix.
      have Hl1 : length (pctx_set K (take (px_len px (length x)) x) y) = px_len px (length x).
      { rewrite pctx_set_length // length_take. lia. }
      have Hl2 : length (pctx_bset K (take (px_len px (length x)) x) o fb) = px_len px (length x).
      { rewrite pctx_bset_length length_take. lia. }
      rewrite take_app_length' // drop_app_length' // take_app_length' // drop_app_length' //.
      by rewrite IHK.
    - intros (_ & Hk & _ & Hs & Hin) Hy. px_len_fix.
      have Hl1 : length (take (px_len px (length x)) x) = px_len px (length x) by rewrite length_take; lia.
      rewrite take_app_length' // drop_app_length' // take_app_length' // drop_app_length' //.
      by rewrite IHK.
    - destruct x as [|z zs]; [by intros [? _]|]. intros [_ Hin] Hy. by rewrite /= IHK.
    - intros [Hs Hin] Hy.
      have Hl : length (array_to_list x) = n by rewrite length_array_to_list.
      rewrite !array_to_list_parray !parray_to_list_set ?pctx_set_length ?pctx_bset_length //.
      rewrite IHK //. apply parray_set_indep. by rewrite pctx_set_length ?pctx_bset_length; [|done|by apply pctx_in_bset].
    - intros (_ & Hin) Hy. rewrite /union_get /union_put in Hin Hy |- *.
      destruct (x.2 -!! i) as [z|] eqn:Hz; [|done].
      rewrite /= !(pset_lookup (F:=λ 𝔄, option (~~𝔄))) /= pctx_hole_offset_set // IHK //.
      f_equal. by rewrite !pset_pset.
    - intros. by apply IHK.
    - intros [Hl Hin] Hy. rewrite (take_pad_eq x) ?length_array_to_list //.
      rewrite (decide_True _ _ Hl).
      rewrite decide_True ?length_array_to_list // parray_set_array_to_list.
      by rewrite take_ge ?length_array_to_list // drop_ge ?length_array_to_list // app_nil_r IHK // parray_set_array_to_list.
    - intros (_ & Hk & Hin) Hy. rewrite !nth_list_insert // !list_insert_insert IHK //.
  Qed.
End pctx_bset_set.

(** * Frozen bytes at a backend

    The frozen bytes of a value at a backend [bk] are its plain bytes there and the facts and
    move rights of its value ([bytes_frz_g]); the splits of the frozen bytes of a box and of a
    struct follow those of [bytes_frz_g]. *)

Section bkfrz.
  Context `{!typeG Σ}.

  Lemma bkfrz_g {𝔄} bk (ty: type 𝔄) l x fbs :
    bkfrz bk ty l x fbs ⊣⊢ bkfbytes bk l fbs ∗ bytes_frz_g ty l x fbs.
  Proof. by rewrite bkfrz_b bytes_frz_b_g. Qed.

  (** A box: the cell of its pointer. *)
  Lemma bkfrz_box_gen {𝔄} bk (ty: type (boxₛ 𝔄)) x l fbs :
    bkfrz bk ty l x fbs ⊣⊢ ∃ bs, ⌜fbs = inr <$> bs⌝ ∗ ptr_vcell_atb bk l x.1.1 (syn_pmeta x.2) bs.
  Proof.
    rewrite bkfrz_g. iSplit.
    - iIntros "[B G]". iDestruct (bytes_frz_g_fval with "G") as %[fv Hfv].
      rewrite ty_fval_nocell in Hfv; [|done]. apply fmap_Some in Hfv as (v & Hv & _).
      rewrite (bytes_frz_g_plain _ _ _ v) //. iDestruct "G" as %(Hfbs & Hb & Hal).
      rewrite ty_bytes_syn syn_bytes_box_gen in Hb. rewrite ty_align_box in Hal.
      iExists _. iSplit; [done|]. rewrite ptr_vcell_atb_eq bkmt_b /bkbytes -Hfbs. by iFrame.
    - iIntros "(%bs & -> & C)". rewrite ptr_vcell_atb_eq bkmt_b /bkbytes.
      iDestruct "C" as "(B & %Hpv & %Hal)". iFrame "B". by iApply bytes_frz_g_box_gen.
  Qed.

  (** The frozen bytes [fbss] of the fields of a struct at the offsets [offsets], at [bk]. *)
  Fixpoint fields_bkfrz {𝔄l} (bk: bkend) (l: thin_ptr) (offsets: list nat) (tyl: typel 𝔄l) {struct tyl} :
      plist (~~) 𝔄l → list (list fbyte) → iProp Σ :=
    match tyl in hlist _ 𝔄l return plist (~~) 𝔄l → list (list fbyte) → iProp Σ with
    | +[] => λ _ fbss, ⌜fbss = []⌝
    | ty +:: tyl' => λ xs fbss,
        match offsets, fbss with
        | o :: offsets', fb :: fbss' => bkfrz bk ty (l +ₗ o) (phd xs) fb ∗
            fields_bkfrz bk l offsets' tyl' (ptl xs) fbss'
        | _, _ => False
        end
    end%I.

  Lemma fields_bkfrz_g {𝔄l} bk l offsets (tyl: typel 𝔄l) xs fbss :
    length offsets = length 𝔄l →
    fields_bkfrz bk l offsets tyl xs fbss ⊣⊢
      ([∗ list] o; fb ∈ offsets; fbss, bkfbytes bk (l +ₗ Z.of_nat o) fb) ∗
      fields_bytes_frz_g l offsets tyl xs fbss.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets] fbss Hlen;
      simpl in *; try lia.
    - destruct fbss; simpl; iSplit; [by iIntros|by iIntros "[_ $]"|by iIntros "%"|by iIntros "[[] _]"].
    - destruct fbss as [|fb fbss]; simpl; [iSplit; [by iIntros "[]"|by iIntros "[[] _]"]|].
      rewrite IH; [|lia]. rewrite bkfrz_g. iSplit; iIntros "[[$ $] [$ $]]".
  Qed.

  (** A struct: its fields at their offsets, over the plain bytes [bs] of its padding. *)
  Lemma bkfrz_struct {𝔄l} bk L (ty: type (structₛ L 𝔄l)) (tyl: typel 𝔄l) l xs fbs :
    bkfrz bk ty l xs fbs ⊣⊢
      ∃ fbss bs, ⌜fbs = fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)⌝ ∗
        fields_bkfrz bk l (struct_offsets L 𝔄l) tyl xs fbss ∗
        struct_vpad_atb bk L false 𝔄l (syn_pmeta xs) l bs.
  Proof.
    setoid_rewrite struct_vpad_atb_eq. rewrite bkfrz_g. iSplit.
    - iIntros "[B G]".
      iDestruct (bytes_frz_g_struct_split _ _ tyl with "G") as (fbss bs (-> & Hlbs & Hal)) "Fs".
      iDestruct (fields_bytes_frz_g_lengths with "Fs") as %Hfl.
      rewrite -(struct_bytes_xr bk L fbss l bs) //. iDestruct "B" as "[Bf Bp]".
      iExists fbss, bs. iSplit; [done|]. rewrite fields_bkfrz_g; [|apply length_struct_offsets].
      by iFrame.
    - iIntros "(%fbss & %bs & -> & Fs & [%Hlbs Bp] & %Hal)".
      rewrite fields_bkfrz_g; [|apply length_struct_offsets]. iDestruct "Fs" as "[Bf Fs]".
      iDestruct (fields_bytes_frz_g_lengths with "Fs") as %Hfl.
      rewrite -(struct_bytes_xr bk L fbss l bs) //. iFrame "Bf Bp".
      by iApply (bytes_frz_g_struct with "Fs").
  Qed.

  (** The fields [OfTy] of a struct at constant byte states, at [bk]: their frozen bytes. *)
  Lemma fields_ofty_bownb {iv: bool} {ob} bk c m {𝔄l} offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l)
      fbss d g tid l :
    fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk ob c false iv lt m) (hmap (λ _ ty, OfTy ty) tyl))
      (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl))
      (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs)
      ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss) d g tid l ⊣⊢
    fields_bkfrz bk l offsets tyl xs fbss ∗ ▷^m ty_gho_own (fields_ty tyl) xs d g tid.
  Proof.
    revert offsets fbss. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets fbss; simpl.
    - destruct fbss; simpl; iSplit; try (iIntros "%H"; done);
        try (iIntros "_"; iSplit; [done|by iApply bi.laterN_intro]); by iIntros "[% _]".
    - destruct offsets as [|o offsets], fbss as [|fb fbss]; simpl;
        try (iSplit; [by iIntros "[]"|by iIntros "[[] _]"]).
      destruct xs as [x xs]. rewrite IH bi.laterN_sep /bleaf /ofty_rel_bb /ofty_owned_atb /=. iSplit.
      + iIntros "[(%bπ & %Ht & %y & %fb' & -> & %Hb & B & G) [Bs Gs]]".
        rewrite (_: fb' = fb); [iFrame|]. pose proof (Ht inhabitant) as Ht'. rewrite Hb in Ht'.
        by injection Ht' as ->.
      + iIntros "[[B Bs] [G Gs]]". iFrame. iExists (λ _, fb). iSplit; [done|].
        iSplit; [done|]. iPureIntro. by intros.
  Qed.

  Lemma fields_ofty_bownb_const {iv: bool} {ob} bk c m {𝔄l} offsets (tyl: typel 𝔄l) (xs: plist (~~) 𝔄l)
      bπs d g tid l :
    fields_bnode offsets (hmap (λ _ lt, ltype_obownb bk ob c false iv lt m) (hmap (λ _ ty, OfTy ty) tyl))
      (hcmap (λ _ lt, lty_pat lt) (hmap (λ _ ty, OfTy ty) tyl))
      (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs)
      bπs d g tid l -∗ ⌜∃ fbss, bπs = (λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss⌝.
  Proof.
    revert offsets bπs. induction tyl as [|𝔄 𝔄l ty tyl IH]; intros offsets bπs; simpl.
    - iIntros "->". by iExists [].
    - destruct offsets as [|o offsets], bπs as [|bπ bπs]; simpl; try by iIntros "[]".
      destruct xs as [x xs]. iIntros "[(%bπ' & %Ht & %y & %fb & _ & %Hb & _) F]".
      iDestruct (IH with "F") as %[fbss ->]. iPureIntro. exists (fb :: fbss). simpl. f_equal.
      fun_ext=> π. by rewrite Ht Hb.
  Qed.

  Lemma bkfrz_aligned {𝔄} bk (ty: type 𝔄) l x fbs : bkfrz bk ty l x fbs -∗ ⌜thin_ptr_aligned l (ty_align ty)⌝.
  Proof. rewrite bkfrz_b. apply bytes_frz_b_aligned. Qed.

  (** A typed load of a value without cells from its frozen bytes at a backend, through the
      guard of the storages ([bkfbytes_guard]; no later): the bytes are plain and stay. *)
  Lemma wp_bkfrz_load_nocell {𝔄} E bk (ty: type 𝔄) l x fbs Q :
    ↑naN ⊆ E → syn_nocell 𝔄 →
    bk_wf bk -∗ bkfrz bk ty l x fbs -∗
    (∀ w0, ⌜ty.(ty_val) x = Some w0⌝ -∗ check_upd E (ty_mty ty) w0 True Q) -∗
    WP Load Na1Ord (ty_mty ty) #l @ E {{ w, ∃ w0 bs, ⌜w = MLitV w0 ∧ ty.(ty_val) x = Some w0⌝ ∗
      bkmt bk l bs ∗ ⌜fbs = inr <$> bs ∧ length bs = ty_bsize ty ∧ pb_reads_ok (syn_pbytes 𝔄) bs⌝ ∗
      Q }}.
  Proof.
    iIntros (HE Hnc) "#W B Chk". rewrite bkfrz_g. iDestruct "B" as "[B G]".
    iDestruct (bytes_frz_g_fval with "G") as %[fv Hfv].
    rewrite ty_fval_nocell // in Hfv. apply fmap_Some in Hfv as (w0 & Hw0 & _).
    rewrite (bytes_frz_g_plain _ _ _ w0) //. iDestruct "G" as %(Hfbs & Hb & Hal).
    set bs := fb_erase <$> fbs. rewrite -/bs in Hfbs Hb.
    have Hd : decode_value (ty_mty ty) bs = Some w0 by eapply ty_bytes_decode.
    iAssert (bkbytes bk l bs &&{↑naN}&&> l ↦b bs)%I as "#Gd".
    { rewrite /bkbytes -gfbytes_bytes. iApply bkfbytes_guard; [|done].
      trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|done]. }
    iEval (rewrite Hfbs -/(bkbytes bk l bs)) in "B".
    iMod lc_zero as "Lc0".
    iApply (wp_load_na_guarded_chk E l (ty_mty ty) bs _ (bkbytes bk l bs) 0 _ with "[$Gd $B $Lc0 Chk]");
      [done|exact Hal|exact Hd| |].
    { by iApply "Chk". }
    iIntros "!> [B Q]". iExists w0, bs. rewrite bkmt_b. iFrame "B Q". iPureIntro.
    split; [done|]. split; [done|]. split; [by eapply decode_value_length|].
    rewrite -ty_mty_eq in Hd. by eapply pb_reads_ok_decode.
  Qed.

  (** A sized place at a backend [bk] that is [[]] at a fat position: at the flag [false]. *)
  Lemma ltype_obownb_unfat {iv: bool} {o 𝔄} `{!Sized 𝔄} bk c (v: bool) (lt: lty 𝔄) m p r tπ d g tid l :
    (v → bk = []) →
    ltype_obownb bk o c v iv lt m p r tπ d g tid l ⊣⊢ ltype_obownb bk o c false iv lt m p r tπ d g tid l.
  Proof. destruct v; [|done]. intros Hv. rewrite (Hv I). apply ltype_obown_sized. Qed.

  (** The backend of the hole of the root box of an owned place: well-formed, and [[]] at a fat
      position. *)
  Lemma vroot_bframe_hole_bk {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm x ζm r tπh Xh bkh bs d g tid l :
    vroot_bframe K n pm x ζm r tπh Xh bkh bs d g tid l ⊢ ⌜pctx_hfat K true → bkh = []⌝ ∗ bk_wf bkh.
  Proof.
    iIntros "(%tπ & _ & _ & _ & _ & Fr)". iDestruct (pctx_obgownb_hfat with "Fr") as %Hf.
    iDestruct (pctx_obgownb_bkwf with "Fr") as "#W". iSplit.
    - iPureIntro. intros H. by destruct (Hf H) as [?|[? _]].
    - iApply "W". iApply bk_wf_nil.
  Qed.
End bkfrz.

(** An owned path is a position a leaf can be moved out of. *)
Lemma pctx_owned_movable `{!typeG Σ} {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxOwnedPath K → PctxMovable K.
Proof.
  rewrite /PctxOwnedPath /PctxMovable /pctx_movable.
  have G : ∀ b, pctx_owned K → Is_true b → pctx_gmovable K b.
  { induction K; simpl; intros ? Ho Hb; try done; by apply IHK. }
  intros H. by apply G.
Qed.

(** The moves out of the leaf at the hole of [K]: if the frame sees the bytes of the hole as
    exclusive bytes of an unfolded union ([pctx_xseen K]: a field step of a union has the hole
    in its region), the bytes of the hole are shared with the storage of the union, and only a
    value without cells is moved out (a value with cells is moved with the whole union). Decided
    by computation; true on every path without such a union step. *)
Section move_nocell.
  Context `{!typeG Σ}.

  Class PctxMoveNoCell {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    pctx_move_nocell : implb (pctx_xseen K) (syn_nocell 𝔅).

  Lemma pctx_move_nocell_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxMoveNoCell K} :
    pctx_xseen K → syn_nocell 𝔅.
  Proof.
    rename select (PctxMoveNoCell K) into H. rewrite /PctxMoveNoCell in H.
    destruct (pctx_xseen K), (syn_nocell 𝔅); simpl in *; done.
  Qed.

  (** The side condition of [type_move_place_instr]: a value without cells, or a path whose
      unions have no valid sibling of the field of the hole ([PctxUExcl K]: the bytes of the
      hole are exclusive, and its cells are moved out with the value). *)
  Class PctxMoveOk {𝔅 𝔄} (K: pctx 𝔅 𝔄) : Prop :=
    pctx_move_ok : PctxMoveNoCell K ∨ PctxUExcl K.

  Global Instance pctx_move_ok_of_nocell {𝔅 𝔄} (K: pctx 𝔅 𝔄) : PctxMoveNoCell K → PctxMoveOk K.
  Proof. by left. Qed.

  Lemma pctx_move_ok_nocell {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxMoveOk K} :
    pctx_xseen K → ¬ pctx_uexcl K → syn_nocell 𝔅.
  Proof.
    rename select (PctxMoveOk K) into H. intros Hx Hu.
    destruct H as [H|H]; [by apply (pctx_move_nocell_xseen K)|done].
  Qed.
End move_nocell.
Global Hint Extern 0 (PctxMoveNoCell _) => exact I : typeclass_instances.
Global Hint Extern 0 (PctxMoveOk _) =>
  first [exact (or_introl I) | exact (or_intror I)] : typeclass_instances.

Section typing.
  Context `{!typeG Σ}.

  (** * Converting between owned pointers and owned places *)

  Lemma tctx_own_to_oplace_gen {𝔄} E L p n (ty: type 𝔄) :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    tctx_incl E L +[p ◁ᵥ own_ty n ty] +[p ◁ₗown{n} OfTy ty] (λ post '-[a], post -[(a, [])]).
  Proof.
    intros Hk. split; [by intros ??? [? []]|].
    iIntros (G tid [[[l bs] x] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct (tctx_val_elim with "T") as (v Hp w D [-> Hw]) "(⧖ & Own)".
    rewrite -ty_val_eq in Hw. apply syn_val_box_gen in Hw as (-> & _ & _).
    destruct D as [|d]; [done|]. iEval (rewrite /=) in "Own".
    iDestruct "Own" as "(Pt & (Fr & %Hv & Vp) & Gho)".
    iAssert (▷ pm_vtable_own (syn_pmeta x))%I as "#Vtable". { iNext. by iApply ty_gho_own_pm_vtable. }
    iDestruct (oroot_own_ty_frz_inv n ty with "Pt Fr [//] Vtable") as "(Pt & %Hvr & Fr)"; [done|].
    iMod cumulative_time_receipt_0 as "⧗".
    iModIntro. iExists -[(((l, bs), x), [])]. iFrame "Obs". iSplit; [|done].
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|]. iSplit; [iPureIntro; solve_lty_wf|].
    iExists (S d), d, (S d). iFrame "⧖ ⧗ Fr Vp".
    iSplit; [done|]. iSplit; [done|]. iSplit; [iPureIntro; lia|].
    rewrite /vroot_bown. iExists (λ _, bt_leaf bs).
    iSplit; [iPureIntro; intros π; by rewrite prfn_breg_in|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|].
    rewrite /= /bleaf /rofty_rel_b /rofty_owned_at. iExists (λ _, bs). iSplit; [done|].
    iExists x, bs. iSplit; [done|]. iSplit; [done|]. iSplit; [done|]. by iFrame.
  Qed.

  Lemma tctx_own_to_oplace {𝔄} `{!Sized 𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ᵥ own_ty n ty] +[p ◁ₗown{n} OfTy ty] (λ post '-[a], post -[(a, [])]).
  Proof. apply tctx_own_to_oplace_gen. by left. Qed.

  (** Folding an owned place into a box: the box value is unchanged (it records the bytes of its
      pointee). *)
  Lemma tctx_oplace_to_own {𝔄} E L p n (ty: type 𝔄) :
    tctx_incl E L +[p ◁ₗown{n} OfTy ty] +[p ◁ᵥ own_ty n ty] (λ post '-[x], post -[x.1]).
  Proof.
    split; [by intros ??? [? []]|].
    iIntros (G tid [[[[l bs] x] ζm] []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iDestruct "T" as (v Hp _ D d g) "(⧖ & _ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    iDestruct (vroot_bown_ofty with "Own") as "[Pt Gho]".
    iDestruct (oroot_own_ty_frz n ty with "Pt [//] Fr") as "(Pt & Fr & %Hv)".
    iModIntro. iExists -[((l, bs), x)]. iFrame "Obs". iSplit; [|done].
    iApply (tctx_val_intro tid p (own_ty n ty) ((l, bs), x) _ D with "⧖ [-]");
      [done|rewrite -ty_val_eq /=; by apply (ptr_val_vvalid ty)|].
    destruct D as [|D]; [lia|]. rewrite /=.
    iFrame "Pt Fr Vp". iSplit; [done|]. iNext.
    iDestruct (ty_gho_own_depth_mono _ d g D (S D) with "Gho") as "[$ _]"; lia.
  Qed.

  (** * Changing the place type of a subplace *)

  (** A change of the hole that keeps its bytes and its masks, with the marks condition: allowed
      at every context ([hole_keep_cond], [hole_keep_ucond]). *)
  Definition hole_keep {𝔅} (r r': prfn 𝔅) (tπ tπ': proph btree) : Prop :=
    hole_same r r' tπ tπ' ∧ hole_rpin None r tπ tπ'.

  Lemma hole_keep_cond {𝔅} (r r': prfn 𝔅) tπ tπ' : hole_keep r r' tπ tπ' → hole_cond None r r' tπ tπ'.
  Proof. intros [Hs Hr]. split; [|done]. by right. Qed.

  Lemma hole_keep_ucond {𝔅 𝔄} (K: pctx 𝔅 𝔄) (r r': prfn 𝔅) tπ tπ' :
    hole_keep r r' tπ tπ' → hole_ucond K None r r' tπ tπ'.
  Proof. intros [Hs _]. by right. Qed.

  Lemma hole_keep_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) k (r r': prfn 𝔅) tπ tπ' :
    hole_keep r r' tπ tπ' → hole_ok K k None r r' tπ tπ'.
  Proof. intros H. destruct k; [|done]. split; [by apply hole_keep_cond|by apply hole_keep_ucond]. Qed.

  (** The same tree bytes and the same masks keep the hole, with the marks condition. *)
  Lemma hole_keep_bytes {𝔅} (r r': prfn 𝔅) (tπ tπ': proph btree) :
    (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)) → (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) →
    hole_rpin None r tπ tπ' → hole_keep r r' tπ tπ'.
  Proof. intros Hb Hm Hr. split; [|done]. split; [done|]. intros π. apply Hm. Qed.

  (** A conversion of a hole in [Owned m] mode at its byte tree, at any well-formed backend [bk]
      ([[]] at a fat position: at the flag [v]), at any validity flag [iv], that keeps the bytes
      and the masks of the hole ([hole_keep]), with a relation [f] between the old and the new
      value of the hole. *)
  Definition hole_bconv (v: bool) (m: nat) {𝔅} (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    ∀ bk iv y ζm q tπ d g tid l, (v → bk = []) →
      bk_wf bk -∗
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={⊤}=∗
      ∃ y' tπ', ⌜f y y'⌝ ∗ ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y' ζm q) tπ tπ'⌝ ∗
        ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' y' ζm q) tπ' d g tid l.

  (** The same tree bytes and the same masks give the keep condition, with the marks
      condition. *)
  Lemma hole_cond_same_bytes {𝔅} (r r': prfn 𝔅) (tπ tπ': proph btree) :
    (∀ π, bt_bytes (tπ' π) = bt_bytes (tπ π)) → (∀ n π, prfn_bmask r' n π = prfn_bmask r n π) →
    hole_rpin None r tπ tπ' → hole_cond None r r' tπ tπ'.
  Proof. intros Hb Hm Hr. split; [|done]. right. split; [done|]. split; [done|]. intros π. apply Hm. Qed.

  (** A new tree with the marks of the old one keeps them. *)
  Lemma hole_rpin_same_marks {𝔅} (r: prfn 𝔅) (tπ tπ': proph btree) :
    (∀ π, bt_marks (tπ' π) = bt_marks (tπ π)) → hole_rpin None r tπ tπ'.
  Proof. intros H π. rewrite /bmask_plug.hole_rpin_at H. apply bmask_plug.rmarks_keep_refl. Qed.

  (** A new leaf tree has no marks. *)
  Lemma hole_rpin_leaf {𝔅} ob (r: prfn 𝔅) (tπ: proph btree) fbπ :
    hole_rpin ob r tπ (λ π, bt_leaf (fbπ π)).
  Proof. apply hole_rpin_nomarks. intros π. by rewrite bt_marks_leaf. Qed.
  (** The tree of a leaf [OfTy] has no marks. *)
  Lemma ltype_obown_ofty_nomarks {iv: bool} {o} b {𝔄} (ty: type 𝔄) m p r tπ d g tid l :
    ltype_obown o false b iv (OfTy ty) m p r tπ d g tid l ⊢
    ⌜∀ π, bt_marks (tπ π) = replicate (length (bt_bytes (tπ π))) None⌝.
  Proof. cbn [ltype_obownb]. iIntros "(%bπ & %Ht & _)". iPureIntro. intros π. by rewrite Ht bt_marks_leaf. Qed.

  (** A conversion of a hole as [hole_bconv] that takes the resource [R] and gives [R'] (e.g. the
      token of a drop flag, [typing/maybe_moved.v]). *)
  Definition hole_bconv_res (v: bool) (m: nat) (R R': iProp Σ) {𝔅} (lt lt': lty 𝔅)
      (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    ∀ bk iv y ζm q tπ d g tid l, (v → bk = []) →
      bk_wf bk -∗ R -∗
      ltype_obownb bk false false v iv lt m (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ={⊤}=∗
      ∃ y' tπ', ⌜f y y'⌝ ∗ ⌜hole_keep (lty_rfn lt y ζm q) (lty_rfn lt' y' ζm q) tπ tπ'⌝ ∗ R' ∗
        ltype_obownb bk false false v iv lt' m (lty_pat lt') (lty_rfn lt' y' ζm q) tπ' d g tid l.

  (** Changing the place type of the hole of an owned place, with a conversion at byte trees
      that takes and gives resources ([hole_bconv_res]) and a new value of the hole related to
      the old one by [f]; the exclusive bytes of the hole are kept ([lty_excl]). *)
  Lemma oplace_change_bhole_res {𝔅 𝔄} tid p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅)
      (f: ~~𝔅 → ~~𝔅 → Prop) (R R': iProp Σ) x :
    (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos (POwn n K)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → lty_xexcl lt' = lty_xexcl lt →
    (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    hole_bconv_res (pctx_hfat K true) (pctx_mode K 1) R R' lt lt' f →
    R -∗ tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt) x ={⊤}=∗
      ∃ y', ⌜f (pctx_get K x.1.2) y' ∧ pctx_in K x.1.2⌝ ∗ R' ∗
        tctx_elt_interp tid (p ◁ₗown{n} pctx_plug K lt') ((x.1.1, pctx_set K x.1.2 y'), x.2).
  Proof.
    intros Hh Hto Hf Hsz Hnb Hx Hfm Hown. destruct x as [[[l bs] x₀] ζm].
    iIntros "R T".
    iDestruct "T" as (v Hp Hwf D d g) "(⧖ & ⧗ & -> & %Hvr & Vp & %Hle & Fr & Own)".
    have ? : PctxSwf K.
    { apply (pctx_swf_of_wf (POwn n K) lt); [|done].
      have [Hs|Hs] : lty_snode lt ∨ ¬ lty_snode lt by destruct lt; simpl; tauto.
      - by apply Hh.
      - by eapply pctx_hnsl_of_wf. }
    have Hok' : lty_pmok lt' by apply (lty_pmok_of_wf_to (POwn n K) lt lt' Hwf Hto).
    rewrite !lty_rfn_plug.
    iDestruct (vroot_bown_gplug_pmeta with "Own") as %Hpm.
    iDestruct (vroot_bown_gplug_open_rfn with "Own") as (tπh bkh) "(H & Rest & _)"; [by destruct Hvr|].
    iDestruct (vroot_bframe_in with "Rest") as %Hin.
    iDestruct (vroot_bframe_hole_bk with "Rest") as "[%Hbv #BK]".
    iMod (Hown with "BK R H") as (y' tπh' Hy' Hc) "[R' H]"; [done|].
    have Hpm' : prfn_pmeta (lty_rfn lt' y' ζm (pctx_path K [])) = syn_pmeta (pctx_get K x₀).
    { rewrite lty_rfn_pmeta //. by apply Hfm. }
    iDestruct (vroot_bframe_change K _ _ _ _ _ (lty_rfn lt' y' ζm (pctx_path K [])) _ tπh'
      _ _ _ _ _ _ _ None with "Rest") as "Rest";
      [done|by rewrite Hpm'|by apply hole_keep_cond|by apply hole_keep_ucond|].
    rewrite vroot_xbytes_none.
    have Hpy : syn_pmeta (pctx_set K x₀ y') = syn_pmeta x₀.
    { apply pctx_set_pmeta; [done|]. by apply Hfm. }
    iModIntro. iExists y'. iSplit; [done|]. iFrame "R'".
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iSplit; [iPureIntro; by apply (lty_wf_plug_to (POwn n K) lt lt')|]. iExists D, d, g.
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts (pctx_plug K lt') 0 0) with "⧗") as "⧗";
      [by apply lty_num_receipts_plug_le|].
    iFrame "⧖ ⧗".
    rewrite /= (oroot_fr_pmeta _ x₀) // (oroot_ok_pmeta _ x₀) // (vptr_ok_pmeta _ _ x₀) // Hpy. iFrame "Fr Vp".
    iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    rewrite !lty_rfn_plug pctx_get_set // pctx_rfn_set //.
    iApply (vroot_bown_gplug_close with "H"); [apply lty_rfn_lshape|]. rewrite Hsz Hpm' Hx. iFrame.
  Qed.

  (** Changing the place type of the hole, with a conversion at byte trees ([hole_bconv]) and a
      new value of the hole related to the old one by [f]. *)
  Lemma tctx_oplace_change_bhole_rel {𝔅 𝔄} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅)
      (f: ~~𝔅 → ~~𝔅 → Prop) :
    (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos (POwn n K)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → lty_xexcl lt' = lty_xexcl lt →
    (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    hole_bconv (pctx_hfat K true) (pctx_mode K 1) lt lt' f →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K lt] +[p ◁ₗown{n} pctx_plug K lt']
      (λ post '-[x], λ mask π, ∀ y', f (pctx_get K x.1.2) y' → pctx_in K x.1.2 →
        post -[((x.1.1, pctx_set K x.1.2 y'), x.2)] mask π).
  Proof.
    intros Hh Hto Hf Hsz Hnb Hx Hfm Hown. split; [intros ?? Heq [? []] ??; simpl; by setoid_rewrite Heq|].
    iIntros (G tid [x []] mask post ?) "_ _ _ _ _ _ $ [T _] Obs".
    iMod (oplace_change_bhole_res tid p n K lt lt' f True True x with "[//] T")
      as (y' [Hy' Hin]) "[_ T]"; [done..| |].
    { iIntros (bk iv y ζm q tπ d g tid' l Hv) "BK _ H". iMod (Hown with "BK H") as (y'' tπ' ??) "H"; [done|].
      iModIntro. iExists y'', tπ'. by iFrame. }
    iModIntro. iExists -[_]. iFrame "T".
    iApply (proph_obs_impl with "Obs"). intros π Hπ. by apply Hπ.
  Qed.

  Lemma tctx_oplace_change_bhole {𝔅 𝔄} E L p n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} (lt lt': lty 𝔅) :
    (lty_snode lt → pctx_hnsl K) → lty_wf_to (pctx_pos (POwn n K)) lt lt' → lty_fold lt' = lty_fold lt →
    lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) → lty_xexcl lt' = lty_xexcl lt →
    hole_bconv (pctx_hfat K true) (pctx_mode K 1) lt lt' (=) →
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K lt] +[p ◁ₗown{n} pctx_plug K lt']
      (λ post '-[x], post -[x]).
  Proof.
    intros Hh Hto Hf Hsz Hnb Hx Hown. eapply tctx_incl_impl.
    { apply (tctx_oplace_change_bhole_rel _ _ _ _ K lt lt' (=) Hh Hto Hf Hsz Hnb Hx); [by intros ?? ->|exact Hown]. }
    - intros post [[[x1 x2] ζ] []] mask π Hπ y' <- Hin. by rewrite /= pctx_set_get.
    - intros ?? Heq [? []] ??; simpl; by setoid_rewrite Heq.
  Qed.

  (** ** Structs at byte trees *)

  Lemma struct_ofty_frz_bown {iv: bool} {o bk} m {𝔄l} L (tyl: typel 𝔄l) xs fbs d g tid l :
    bkfrz bk (struct_ty L tyl) l xs fbs ∗ ▷^m ty_gho_own (struct_ty L tyl) xs d g tid ⊢
    ltype_obownb bk o false false iv (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) m
      (lty_pat (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) (prfn_fields_in L xs)
      (λ _, bt_leaf fbs) d g tid l.
  Proof.
    rewrite (bkfrz_struct bk L _ tyl). iIntros "[(%fbss & %bs & -> & Pt & Pad) Gho]".
    rewrite /prfn_fields_in /struct_bnodeb /=.
    iExists ((λ fb, λ _: proph_asn, bt_leaf fb) <$> fbss), bs.
    rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m)) fields_ofty_bownb.
    iFrame. iPureIntro. intros π. by rewrite /struct_tree -list_fmap_compose bt_fill_leaves.
  Qed.

  Lemma struct_bown_ofty_frz {iv: bool} {o bk} m {𝔄l} L (tyl: typel 𝔄l) xs tπ d g tid l :
    ltype_obownb bk o false false iv (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) m
      (lty_pat (StructLty L (hmap (λ _ ty, OfTy ty) tyl))) (prfn_fields_in L xs) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗ bkfrz bk (struct_ty L tyl) l xs fbs ∗
      ▷^m ty_gho_own (struct_ty L tyl) xs d g tid.
  Proof.
    rewrite /prfn_fields_in /struct_bnodeb /=. iIntros "(%tπs & %bs & %Htπ & F & Pad)".
    rewrite (hmap_lastb_const (λ _ lt, ltype_obownb bk o false false iv lt m)).
    iDestruct (fields_ofty_bownb_const with "F") as %[fbss ->].
    rewrite fields_ofty_bownb. iDestruct "F" as "[Pt Gho]".
    iExists (fill_fields (zip (struct_offsets L 𝔄l) fbss) (inr <$> bs)). iSplit.
    { iPureIntro. intros π. by rewrite Htπ /struct_tree -list_fmap_compose bt_fill_leaves. }
    iFrame "Gho". rewrite (bkfrz_struct bk L _ tyl). iExists fbss, bs. by iFrame.
  Qed.

  Lemma struct_bmask_none {𝔄l} L u (rs: plist (λ 𝔅, prfn 𝔅) 𝔄l) n π :
    pforall (λ _ r, ∀ n π, prfn_bmask r n π = replicate n None) rs →
    prfn_bmask (𝔄:=gstructₛ L u 𝔄l) (inr rs) n π = replicate n None.
  Proof.
    intros H. cbn [prfn_bmask]. apply fill_fields_none. generalize (struct_goffsets L u 𝔄l (prfn_pmeta (𝔄:=gstructₛ L u 𝔄l) (inr rs))) as offsets.
    induction 𝔄l as [|𝔅 𝔄l IH]; intros offsets; [by destruct offsets; constructor|].
    destruct rs as [r rs], H as [Hr H].
    destruct offsets as [|o offsets]; [constructor|]. simpl. constructor; [simpl; by rewrite Hr length_replicate|].
    by apply IH.
  Qed.

  Lemma prfn_bmask_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) n π :
    prfn_bmask (prfn_fields_in L xs) n π = replicate n None.
  Proof.
    apply struct_bmask_none. induction 𝔄l as [|𝔅 𝔄l IH]; [done|]. destruct xs as [x xs].
    split; [|apply IH]. intros ??. by rewrite prfn_bmask_inl.
  Qed.

  (** The fields [OfTy] of a struct have no exclusive bytes. *)
  Lemma lty_excl_struct_ofty {𝔄l} L u (tyl: typel 𝔄l) :
    lty_excl (GStructLty L u (hmap (λ _ ty, OfTy ty) tyl)) = [].
  Proof.
    cbn [slty_excl]. generalize (struct_goffsets L u 𝔄l PMThin).
    induction tyl as [|𝔄 𝔄l ty tyl IH]; intros [|o offsets]; simpl; try done.
  Qed.

  Lemma lty_xexcl_struct_ofty {𝔄l} L u (tyl: typel 𝔄l) :
    lty_xexcl (GStructLty L u (hmap (λ _ ty, OfTy ty) tyl)) = λ _, [].
  Proof. apply functional_extensionality=> m. exact (lty_excl_struct_ofty L u tyl). Qed.

  Lemma struct_ofty_bconv v m {𝔄l} L (tyl: typel 𝔄l) :
    hole_bconv v m (OfTy (struct_ty L tyl)) (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) (=).
  Proof.
    iIntros (bk iv y ζm q tπ d g tid l Hv) "_ H". iModIntro. iExists y.
    iEval (rewrite ltype_obownb_unfat //) in "H". rewrite lty_rfn_struct_ofty.
    iDestruct "H" as (bπ Ht x fbs -> Hb) "[B G]". iExists (λ _, bt_leaf fbs).
    iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_fields_in prfn_bmask_inl. }
    rewrite ltype_obownb_unfat //. iApply struct_ofty_frz_bown. iFrame.
  Qed.

  Lemma struct_bconv_ofty v m {𝔄l} L (tyl: typel 𝔄l) :
    hole_bconv v m (StructLty L (hmap (λ _ ty, OfTy ty) tyl)) (OfTy (struct_ty L tyl)) (=).
  Proof.
    iIntros (bk iv y ζm q tπ d g tid l Hv) "_ H". iModIntro. iExists y.
    iEval (rewrite ltype_obownb_unfat //) in "H". rewrite lty_rfn_struct_ofty.
    iDestruct (struct_bown_ofty_frz with "H") as (fbs Ht) "[B G]".
    iExists (λ _, bt_leaf fbs). iSplit; [done|]. iSplit.
    { iPureIntro. apply hole_keep_bytes; [intros π; by rewrite Ht| |apply hole_rpin_leaf].
      intros n' π. by rewrite prfn_bmask_fields_in prfn_bmask_inl. }
    rewrite ltype_obownb_unfat //. iExists (λ _, fbs). iSplit; [done|]. iExists y, fbs. by iFrame.
  Qed.

  (** ** Structs *)

  Lemma tctx_unfold_oplace_struct {𝔅l 𝔄} E L p n Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxOwnedPath K} `{!TCForall Sized 𝔅l} (tyl: typel 𝔅l) :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (OfTy (struct_ty Lay tyl))]
      +[p ◁ₗown{n} pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))]
      (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros; by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; apply lty_wfg_unfold_struct; [by apply TCForall_Forall|apply lty_ileafb_hmap_ofty]|
       by rewrite /= lty_fold_ofty_fields|done|by rewrite lty_num_receipts_struct_ofty|
       by rewrite ?lty_excl_struct_ofty ?lty_xexcl_struct_ofty|].
    apply struct_ofty_bconv.
  Qed.

  Lemma tctx_fold_oplace_struct {𝔅l 𝔄} E L p n Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxOwnedPath K} (tyl: typel 𝔅l) :
    tctx_incl E L +[p ◁ₗown{n} pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))]
      +[p ◁ₗown{n} pctx_plug K (OfTy (struct_ty Lay tyl))] (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros; by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
       by rewrite /= lty_fold_ofty_fields|done|by rewrite lty_num_receipts_struct_ofty|
       by rewrite ?lty_excl_struct_ofty ?lty_xexcl_struct_ofty|].
    apply struct_bconv_ofty.
  Qed.

  (** ** Owned pointers

      An owned pointer at a leaf with one later (i.e. below no other owned pointer than
      the root) is unfolded by stripping the later in front of the points-to of its
      pointee (which is timeless). Folding back works at any number of laters. *)

  (** The same at byte trees, at a backend [bk]: the tree of the box is that of its pointer. *)
  Lemma ownptr_ofty_unfold_bown1 {iv: bool} {𝔄} bk n (ty: type 𝔄) l' bs x tπ d g tid l E :
    syn_sized 𝔄 ∨ syn_kind 𝔄 ≠ MKThin →
    ltype_obownb bk false false false iv (OfTy (own_ty n ty)) 1 (lty_pat (OfTy (own_ty n ty)))
      (inl (PlaceIn (𝔄:=boxₛ 𝔄) ((l', bs), x))) tπ d g tid l ={E}=∗
    ltype_obownb bk false false false iv (OwnPtrLty n (OfTy ty)) 1 (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (l', bs, inl (PlaceIn x))) tπ d g tid l.
  Proof.
    intros Hk. iIntros "(%bπ & %Ht & %y & %fbs & -> & %Hb & B & H)".
    destruct d as [|d]; simpl; [by iMod "H"|].
    iDestruct "H" as "(Bp & (Fr & >%Hv & >#Vp) & Gho)".
    iAssert (▷ ▷ pm_vtable_own (syn_pmeta x))%I as "#Vtable". { do 2 iNext. by iApply ty_gho_own_pm_vtable. }
    iAssert (▷ (vbytes_frz ty l' x bs ∗ ⌜oroot_ok l' x⌝ ∗ oroot_fr n x l'))%I with "[Bp Fr]"
      as "(>Bp & >%Hok & Fr)".
    { iNext. iApply (oroot_own_ty_frz_inv with "Bp Fr [//] Vtable"). done. }
    rewrite bkfrz_box_gen. iDestruct "B" as (bp ->) "Pt".
    iModIntro.
    rewrite /= /own_bnodeb /ptr_bcellb /bleaf /rofty_rel_b /rofty_owned_at /prfn_pmeta !prfn_wit_in.
    iExists (λ _, bt_leaf bs). iSplitL "Pt"; [iExists bp; iFrame "Pt"; iPureIntro; intros π; by rewrite Ht Hb|].
    iFrame "Fr Vp". iSplit; [done|]. iSplit; [done|].
    iSplit; [iPureIntro; intros π; by rewrite prfn_breg_in|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|]. iExists (λ _, bs). iSplit; [done|].
    iExists x, bs. by iFrame "Bp Gho".
  Qed.

  (** Folding a box at byte trees, at a backend [bk]: the leaf has the bytes of the pointer. *)
  Lemma ownptr_ofty_fold_bown_m {iv: bool} {bk} m {𝔄} n (ty: type 𝔄) l' bs x tπ d g tid l :
    ltype_obownb bk false false false iv (OwnPtrLty n (OfTy ty)) m (lty_pat (OwnPtrLty n (OfTy ty)))
      (inr (l', bs, inl (PlaceIn x))) tπ d g tid l ⊢
    ∃ fbs, ⌜∀ π, tπ π = bt_leaf fbs⌝ ∗
      ltype_obownb bk false false false iv (OfTy (own_ty n ty)) m (lty_pat (OfTy (own_ty n ty)))
        (inl (PlaceIn (𝔄:=boxₛ 𝔄) ((l', bs), x))) tπ d g tid l.
  Proof.
    rewrite /= /own_bnodeb /ptr_bcellb /bleaf /rofty_rel_b /rofty_owned_at /prfn_pmeta !prfn_wit_in.
    iIntros "(%tπ' & (%bp & %Hb & Pt) & %Hok & Vp & % & Fr & %Hpin & _ & %bπl & %Htl & %y & %fb & -> & _ & %Hbf & B & Gho)".
    have -> : fb = bs.
    { set π := @inhabitant _ proph_asn_inhabited. have := Hpin π. by rewrite Htl /= Hbf prfn_breg_in. }
    iExists (inr <$> bp). iSplit; [done|].
    iExists (λ _, inr <$> bp). iSplit; [done|]. iExists ((l', bs), x), (inr <$> bp).
    iSplit; [done|]. iSplit; [done|]. rewrite /ofty_owned_atb bkfrz_box_gen.
    iSplitL "Pt"; [iExists bp; by iFrame|].
    iNext. destruct d as [|d]; [done|]. simpl.
    iDestruct (oroot_own_ty_frz with "B [//] Fr") as "($ & $ & $)". by iFrame.
  Qed.

  Lemma tctx_unfold_oplace_own {𝔅 𝔄} E L p n' (K: pctx (boxₛ 𝔅) 𝔄) `{!PctxOwnedPath K} n (ty: type 𝔅) :
    syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin → pctx_mode K 1 = 1%nat →
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (OfTy (own_ty n ty))]
      +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy ty))] (λ post '-[x], post -[x]).
  Proof.
    intros Hk Hm. apply (tctx_oplace_change_bhole _ _ _ _ K);
      [intros; by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; by apply lty_wfg_unfold_own|done..|].
    rewrite Hm. iIntros (bk iv [[l' bs] y] ζm q tπ d g tid l Hv) "_ H".
    iEval (rewrite ltype_obownb_unfat //) in "H".
    iMod (ownptr_ofty_unfold_bown1 with "H") as "H"; [done|].
    iModIntro. iExists _, tπ. iSplit; [done|]. rewrite ltype_obownb_unfat //. iFrame "H". iPureIntro.
    apply hole_keep_bytes; [done| |by apply hole_rpin_same_marks]. intros n'' π. done.
  Qed.

  (** Folding a box: its value is unchanged (it records the bytes of its pointee). *)
  Lemma tctx_fold_oplace_own {𝔅 𝔄} E L p n' (K: pctx (boxₛ 𝔅) 𝔄) `{!PctxOwnedPath K} n (ty: type 𝔅) :
    tctx_incl E L +[p ◁ₗown{n'} pctx_plug K (OwnPtrLty n (OfTy ty))]
      +[p ◁ₗown{n'} pctx_plug K (OfTy (own_ty n ty))] (λ post '-[x], post -[x]).
  Proof.
    apply (tctx_oplace_change_bhole _ _ _ _ K).
    - intros; by apply pctx_hnsl_nslice.
    - apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done].
    - done.
    - done.
    - done.
    - done.
    - iIntros (bk iv [[l' bs] y] ζm q tπ d g tid l Hv) "_ H !>".
      iEval (rewrite ltype_obownb_unfat //) in "H".
      iDestruct (ownptr_ofty_fold_bown_m with "H") as (fbs Hb) "H".
      iExists ((l', bs), y), tπ. rewrite ltype_obownb_unfat //. iFrame "H". iPureIntro. split; [done|].
      apply hole_keep_bytes; [done| |by apply hole_rpin_same_marks]. intros n'' π. done.
  Qed.

  (** * Unblocking a leaf *)

  (** On an owned path: no unique borrow (no later credit for the access below the root
      pointer, the hole in [Owned] mode), one later per owned pointer. *)
  Lemma pctx_ulfts_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_owned K → pctx_ulfts K = [].
  Proof. induction K; simpl; intros H; try done; by apply IHK. Qed.

  (** On an owned path, the access needs no alive lifetime. *)
  Lemma lctx_lft_alive_alft_owned E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_owned K → lctx_lft_alive E L (pctx_lft K).
  Proof. induction K; simpl; intros H; try done; try by apply IHK. apply lctx_lft_alive_static. Qed.

  Lemma pctx_vacc_cred_own {𝔅 𝔄} n (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} D :
    pctx_vacc_cred (POwn n K) D = 0.
  Proof. rewrite /pctx_vacc_cred /= pctx_ulfts_owned //. Qed.

  Lemma pctx_hmode_owned {𝔅 𝔄} (K: pctx 𝔅 𝔄) m : pctx_owned K → pctx_hmode K m = m + pctx_dlev K.
  Proof. induction K in m |- *; simpl; intros H; try done; try lia; rewrite IHK //; lia. Qed.

  (** At a position a leaf can be moved out of, the hole is not the whole referent of a
      unique borrow. *)
  Lemma pctx_gmovable_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_gmovable K b → pctx_uend K = None.
  Proof.
    induction K in b |- *; simpl; try done; try (by apply IHK).
    destruct K; simpl; try done; intros H; exact (IHK false H).
  Qed.

  (** Once [α] has ended, the leaf at the hole of [K] is unblocked: it gets the final
      contents of its borrow, whose value is the final value of the borrow and whose bytes are
      the final bytes of the borrow ([oplace_blk_finb]), written into the root and the boxes
      above the hole ([pctx_wset]). The current value of the place only changes at the hole.
      Unblocking pays with the cumulative time receipt of the blocked leaf. The unions of the path
      have no valid sibling of the hole's field ([PctxUExcl K]): the bytes of the hole change.
      The hole is reached by the exclusive access [vroot_bacc_gen_olft_m] (no lifetime needs to
      be alive on an owned path). *)
  Lemma unblock_tctx_oplace {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxUExcl K} (ty: type 𝔅)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lctx_lft_alive E L (ty_lft ty) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (UniqBlocked ty α) +:: T)
      (p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'),
        x'.1 = pctx_wset (POwn n K) x.1 (pctx_get K x'.1.2) (oplace_blk_finb K x π) ∧ x'.2 = x.2 ∧
        vπ (pctx_get K x'.1.2) π = oplace_blk_fin K x π ∧ f π xl xl').
  Proof.
    iIntros (Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x ζm].
    have ? : PctxNoShr K by apply pctx_owned_noshr.
    have HUx : PctxUExcl (POwn n K) by exact PctxUExcl0.
    have HM : PctxMovable (POwn n K) by apply pctx_owned_movable; apply _.
    have Hu : pctx_uend (POwn n K) = None by apply (pctx_gmovable_uend (POwn n K) true), HM.
    iDestruct (vplace_own_open (POwn n K) (UniqBlocked ty α) x ζm with "Own") as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hwf' : lty_wf (pctx_plug (POwn n K) (OfTy ty)).
    { by eapply (lty_wf_plug_leaf (POwn n K) (UniqBlocked ty α)). }
    have ? : PctxSwf K.
    { apply (pctx_swf_of_wf_ns (POwn n K) (UniqBlocked ty α)); [by intros ?|exact Hwf]. }
    iEval (cbn [lty_vnrc pctx_plug]) in "⧗".
    iDestruct (cumulative_time_receipt_mono (lty_num_receipts (pctx_plug K (OfTy ty)) 0 0 + 1)
      with "⧗") as "⧗"; [rewrite lty_num_receipts_plug_uniq_blocked; lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗b]".
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lty". iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iDestruct (guards_transitive with "GhT Lty") as "#Gty".
    (* The exclusive access to the leaf. *)
    iMod lc_zero as "£0".
    iAssert (£(pctx_vacc_cred (POwn n K) D))%I with "[£0]" as "£a"; [by rewrite pctx_vacc_cred_own|].
    iMod (vroot_bacc_gen_olft_m true (POwn n K) (UniqBlocked ty α) _ x ζm D tid v ⊤ True%I
      with "LFT PROPH UNIQ [] [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [exact hole_xhook_excl|apply (pctx_hnsl_of_wf _ (UniqBlocked ty α)); [by intros ?|exact Hwf]|done|solve_ndisj|by rewrite prfn_pmeta_ublk|solve_lshape| |
       by iApply pctx_olft_movable_guard|].
    { intros _ Hx. split; [done|]. by right. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned (POwn n K)) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned (POwn n K)) //) in "Cl".
    set y := pctx_get (POwn n K) x.
    set mh := pctx_hmode (POwn n K) 0.
    set lK := pctx_vloc (POwn n K) (lty_size (UniqBlocked ty α)) x.
    have Hmh : mh = pctx_dlev (POwn n K) by rewrite /mh pctx_hmode_owned.
    (* The byte state of the leaf and its inheritance, at a fat position or not. *)
    iEval (cbn [hole_bown ltype_obownb lty_pat lty_rfn]) in "H". iDestruct "H" as (bπ Htπh) "L1".
    iAssert (⌜place_rfn_bpin (blk_rfn y ζm (pctx_vpath (POwn n K))) bπ⌝ ∗
      ⌜place_rfn_bdep (blk_rfn y ζm (pctx_vpath (POwn n K))) bπ⌝ ∗ ⌜∀ π, length (bπ π) = syn_vbsize y⌝ ∗
      ⌜pctx_vfat (POwn n K) = false → syn_sized 𝔅⌝ ∗
      ([†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at ty (syn_pmeta y) lK fv fbs ∗
        guarded_upd lazyE @[ty_lft ty] (∃ d' g', ⧖((mh + S d') `max` g') ∗
          ofty_gho_b mh ty (blk_rfn y ζm (pctx_vpath (POwn n K))) bπ fv fbs d' g' tid)))%I
      with "[L1]" as "(%Hpin & %Hbd & %Hlen & %Hsz & Inh)".
    { destruct (pctx_vfat (POwn n K)); cbn [rleaf_bown leaf_bownb lty_rfn].
      - iDestruct "L1" as "(_ & %Hbd & %Hl & %Hp0 & _ & Inh)". rewrite blk_rfn_wit in Hl.
        iEval (rewrite blk_rfn_wit) in "Inh". by iFrame "Inh".
      - iDestruct "L1" as "(_ & [%Hbd %Hs] & %Hl & %Hp0 & Inh)". iSplit; [done|]. iSplit; [done|].
        iSplit; [iPureIntro; intros π; by rewrite Hl syn_vbsize_sized|]. iSplit; [done|].
        iIntros "D". iMod ("Inh" with "D") as (fv fbs) "[B U]". iModIntro. iExists fv, fbs.
        iFrame "U". by iApply fbytes_at_rfbytes_at. }
    (* Unblock the leaf: fire the inheritance of the borrow and settle it. *)
    iMod (fupd_mask_mono with "(Inh †α)") as (fv fbs) "[B Upd1]"; [rewrite /lazyB; solve_ndisj|].
    iMod (guarded_upd_run with "Gty GP Upd1")
      as "(GP & %d1 & %g1 & #⧖1 & %y1 & %Hfv & Eqz & Gho1)"; [rewrite /lazyE; solve_ndisj|].
    rewrite (rfbytes_at_vbytes_frz _ _ _ y1); [|done]. iDestruct "B" as "[%Hpm1 Pt1]".
    iDestruct (vbytes_frz_length with "Pt1") as %Hlfb.
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hvs.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (mh + (1 + (d1 + d1*(g1+2) + (0 + (d1+1)*(g1+1)) + 1 + 1)))
      with "£") as "[£k [£e £]]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    iDestruct (place_rfn_brel_eqz with "Eqz") as "Eqz". iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iMod (proph_eqz_obs_by_share_b ty with "LFT Gty GP £ Eqz Gho1") as "(#Obs1 & GP & Gho1)".
    (* Close the place at the unblocked state. *)
    have Hlfb' : ∀ π, length fbs = length (bt_bytes (tπh π)).
    { intros π. rewrite Htπh /= Hlen Hlfb Hvs. by apply syn_vbsize_pmeta. }
    iCombine "⧖0 ⧖1" as "⧖D".
    iMod ("Cl" $! (OfTy ty) (lty_rfn (OfTy ty) y1 ζm (pctx_vpath (POwn n K))) d1 g1
      (D `max` ((mh + S d1) `max` g1)) [] 1%Qp True%I (Some fbs) (λ _, bt_leaf fbs)
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖D G' P [] [Pt1 Gho1]") as "(Own & _ & _)".
    { by apply lty_hok_hole_of_wf, (lty_wf_plug (POwn n K) _ Hwf'). }
    { done. }
    { done. }
    { intros ??. apply prfn_rsv_in. }
    { by rewrite /= !prfn_pmeta_inl blk_rfn_wit. }
    { apply lty_rok_in. }
    { solve_lshape. }
    { rewrite -Hmh. lia. }
    { split; [|by left]. split; [|apply hole_rpin_leaf]. left. intros π. rewrite /= prfn_breg_in.
      split; [done|]. apply Hlfb'. }
    { intros _. by left. }
    { iApply (proph_obs_impl with "Obs1")=> π Heq. injection Heq as Heq1 _.
      rewrite !prfn_den_inl /=. f_equal. symmetry. exact Heq1. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obownb lty_pat lty_rfn].
      iExists (λ _, fbs). iSplit; [done|].
      destruct (pctx_vfat (POwn n K)) eqn:Hhf; cbn [rleaf_bown leaf_bownb].
      - iExists y1, fbs. iSplit; [done|]. iSplit; [iPureIntro; by rewrite Hpm1|].
        iSplit; [done|]. iFrame "Pt1". by iApply bi.laterN_intro.
      - iExists y1, fbs. iSplit; [done|]. iSplit; [done|].
        have ? : Sized 𝔅 := Hsz eq_refl. rewrite /ofty_owned_atb /bkfrz -vbytes_frz_sized.
        iFrame "Pt1". by iApply bi.laterN_intro. }
    have Hin' := pctx_in_bset (POwn n K) x 0 fbs Hin.
    iModIntro. iExists dT, ((pctx_set (POwn n K) (pctx_bset (POwn n K) x 0 fbs) y1, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
      iApply (vplace_own_close (POwn n K) (OfTy ty) with "⧖D [⧗r]"); [done| |].
      - by iEval (cbn [lty_vnrc pctx_plug]).
      - rewrite pctx_get_set // pctx_vrfn_set //. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Heq Hf].
    injection Heq as Heq1 Heq2.
    have HinK : pctx_in K (pctx_bset (POwn n K) x 0 fbs).2 by exact Hin'.
    rewrite /= pctx_get_set //. split; [|split; [done|split; [|done]]].
    - rewrite /pctx_wset pctx_bset_set //.
      enough (Hfb : pctx_bset (POwn n K) x 0 (oplace_blk_finb K (x, ζm) π) =
        pctx_bset (POwn n K) x 0 fbs) by (rewrite Hfb; reflexivity).
      rewrite /oplace_blk_finb. cbn [fst snd].
      change (pctx_bget (GPOwn false 0 K)) with (pctx_bget (POwn n K)).
      change (pctx_get K x.2) with y. change (pctx_path K []) with (pctx_vpath (POwn n K)).
      cbn [lty_rfn] in Hagr. fold y in Hagr. have Hw := blk_rfn_wit y ζm (pctx_vpath (POwn n K)).
      revert Hpin Hbd Hagr Heq2 Hw.
      destruct (blk_rfn y ζm (pctx_vpath (POwn n K))) as [y'|x0 fπ fb]; intros Hpin Hbd Hagr Heq2 Hw.
      + (* Nothing was lent: the bytes do not change. *)
        simpl in Hw. subst y'.
        have Hc : ∀ π', bπ π' = bπ inhabitant.
        { intros π'. apply (Hbd [] I). intros ? []%elem_of_nil. }
        have HB : pctx_bagree (POwn n K) x (bπ inhabitant).
        { apply (proj1 Hagr); [intros k π'; by rewrite prfn_bmask_inl|].
          intros π'. by rewrite Htπh /= Hc. }
        rewrite -(Hlen inhabitant) (pctx_bset_bget_agree (POwn n K) x _ HB) -Heq2 Hc.
        by destruct HB as [-> _].
      + by rewrite -(Hpin π) Heq2.
    - rewrite /oplace_blk_fin /=. symmetry. exact Heq1.
  Qed.

  (** Dropping the cells of memory valid at the reads of [𝔄] ([mem_cellv]), with the registry
      opened: plain bytes valid at the reads. *)
  Lemma mem_cellv_forget Reg 𝔄 l :
    greg_open Reg -∗ mem_cellv 𝔄 l ={lazyE}=∗ greg_open Reg ∗
      ∃ bs, l ↦b bs ∗ ⌜length bs = syn_bsize 𝔄 ∧ pb_reads_ok (syn_pbytes 𝔄) bs⌝.
  Proof.
    iIntros "O [(%fv & C)|M]"; [|by iFrame].
    iMod (gcont_forget_open_dec with "O C") as "[$ (%bs & %v & Hbs & %Hd)]"; [apply syn_mty_wf|].
    iModIntro. iExists bs. iFrame. iPureIntro. split; [by eapply decode_value_length|].
    by eapply pb_reads_ok_decode.
  Qed.

  (** Once [α] has ended, the drop-blocked leaf at the hole of [K] ([DropBlocked ty α]) is a
      moved-out leaf ([Moved ty]): the lender gives back the memory of the leaf, valid at the
      reads of [ty], whose cells are dropped with the registry and the later credit of the leaf
      ([drop_lender], [mem_cellv_forget]). The value of the place and its byte state do not change.
      The unions of the path have no valid sibling of the hole's field ([PctxUExcl K]): the
      memory given back becomes the bytes of the hole in the storages of these unions (the
      exclusive access [vroot_bacc_gen_olft_m]). *)
  Lemma unblock_tctx_oplace_drop {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxOwnedPath K} `{!PctxUExcl K}
      (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (DropBlocked ty α) +:: T)
      (p ◁ₗown{n} pctx_plug K (Moved ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof.
    iIntros (Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x ζm].
    have ? : PctxNoShr K by apply pctx_owned_noshr.
    have HUx : PctxUExcl (POwn n K) by exact PctxUExcl0.
    have HM : PctxMovable (POwn n K) by apply pctx_owned_movable; apply _.
    have Hu : pctx_uend (POwn n K) = None by apply (pctx_gmovable_uend (POwn n K) true), HM.
    iDestruct (vplace_own_open (POwn n K) (DropBlocked ty α) x ζm with "Own") as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have ? : PctxSwf K.
    { apply (pctx_swf_of_wf_ns (POwn n K) (DropBlocked ty α)); [by intros ?|exact Hwf]. }
    have Hwf' : lty_wf (pctx_plug (POwn n K) (Moved ty)).
    { apply (lty_wf_plug_to (POwn n K) (DropBlocked ty α)); [|done|done].
      apply lty_wf_to_all=> s Hs. exact Hs. }
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †α T") as (dT xl') "[#⧖T ToT']".
    (* The exclusive access to the leaf. *)
    iMod lc_zero as "£0".
    iAssert (£(pctx_vacc_cred (POwn n K) D))%I with "[£0]" as "£a"; [by rewrite pctx_vacc_cred_own|].
    iMod (vroot_bacc_gen_olft_m true (POwn n K) (DropBlocked ty α) _ x ζm D tid v ⊤ True%I
      with "LFT PROPH UNIQ [] [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [exact hole_xhook_excl|apply (pctx_hnsl_of_wf _ (DropBlocked ty α)); [by intros ?|exact Hwf]|done|
       solve_ndisj|by rewrite prfn_pmeta_inl|solve_lshape| |by iApply pctx_olft_movable_guard|].
    { intros _ Hx. split; [done|]. by right. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned (POwn n K)) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned (POwn n K)) //) in "Cl".
    iEval (cbn [hole_bown ltype_obownb lty_pat lty_rfn]) in "H".
    iDestruct "H" as (fbs Htπ Hw) "((#GC & £ & Inh) & %Hal & %Hs)".
    iMod (fupd_mask_mono with "(Inh †α)") as "M"; [solve_ndisj|].
    iModIntro. iExists dT, ((x, ζm) -:: xl'). iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'".
    iMod (gcells_open_with with "GC £ [] M") as "M"; [solve_ndisj| |].
    { iIntros (Reg) "O M". iApply (mem_cellv_forget with "O M"). }
    iDestruct "M" as (bs') "[Hbs [%Hlen %Hrd]]".
    iMod ("Cl" $! (Moved ty) _ dh gh D [] 1%Qp True%I None tπh
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖0 G' P [] [Hbs]") as "(Own & _ & _)".
    { by apply lty_hok_hole_of_wf, (lty_wf_plug (POwn n K) _ Hwf'). }
    { done. }
    { done. }
    { intros ??. by rewrite app_nil_r. }
    { done. }
    { apply lty_rok_in. }
    { solve_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { intros _. by left. }
    { by iApply proph_obs_true. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obownb lty_pat lty_rfn].
      iExists bs', fbs. iFrame "Hbs". iPureIntro. rewrite ?ty_bsize_eq.
      split_and!; try done. by destruct (pctx_hinv (POwn n K) false). }
    iModIntro. iApply (step_fupdN_wand with "ToT'"). iIntros ">($ & T' & Obs) !>".
    iSplitR "Obs"; [|by iApply (proph_obs_impl with "Obs")]. iFrame "T'".
    rewrite /tctx_elt_interp. iExists _. iSplit; [done|].
    iApply (vplace_own_close (POwn n K) (Moved ty) with "⧖0 [⧗]"); [done| |done].
    by rewrite (lty_vnrc_plug_eq (POwn n K) (DropBlocked ty α) (Moved ty)).
  Qed.

  (** * The place move

      The number of laters of the hole in [Owned] mode is at most the depth of the path. *)
  Lemma pctx_hmode_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) m : pctx_hmode K m ≤ m + pctx_dlev K.
  Proof.
    induction K in m |- *; simpl; [lia|apply IHK| |apply IHK| | | |apply IHK..];
      [specialize (IHK (m + 1))|specialize (IHK 0)|specialize (IHK (m + 1))|
       specialize (IHK (m + 1))]; lia.
  Qed.

  (** The access to a leaf [OfTy ty] at the hole of [K], at a position it can be moved out of
      ([PctxMovable]: on an owned path, or in the contents of an opened node below the
      unique borrows; the root step, [PctxVRoot], is an owned pointer or a unique borrow): a
      CPS around the address of the hole ([pctx_vexpr K p]), which gives the bytes of the leaf
      at the backend [bkh] of the hole and the ownership of the value of the leaf (without
      laters), and a closer that leaves the leaf moved-out ([Moved ty]) given plain bytes of its
      size at [bkh] valid at the reads of its type ([pb_reads_ok]), at the same value of the
      place. The backend is [[]] unless the frame sees the bytes of the hole as exclusive bytes
      of an unfolded union ([pctx_xseen K]) and a union of the path has a valid sibling of the
      field of the hole (not [pctx_uexcl K]); the access is then shared, otherwise exclusive.
      No lifetime needs to be alive ([pctx_olft_movable_guard]). *)
  Lemma wp_vplace_macc {𝔅 𝔄} `{!Sized 𝔅} E (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxMovable K}
      (ty: type 𝔅) x₀ ζm D tid p v Φ :
    lazyE ⊆ E → eval_path p = Some v → lty_wf (pctx_plug K (OfTy ty)) →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ £(3 * D + 5) -∗ ⧖D -∗
    vroot_own (pctx_plug K (OfTy ty)) (pctx_vrfn K x₀ ζm (inl (PlaceIn (pctx_get K x₀)))) D tid v -∗
    (∀ (l: thin_ptr) dh gh bkh, ⌜dh + pctx_dlev K ≤ D ∧ gh ≤ D⌝ -∗
      ⌜bkh ≠ [] → pctx_xseen K ∧ ¬ pctx_uexcl K⌝ -∗
      bk_wf bkh -∗
      (∃ B, ⌜pctx_bagree K x₀ B⌝ ∗ bkfrz bkh ty l (pctx_get K x₀) B) -∗
      ty_gho_own ty (pctx_get K x₀) dh gh tid -∗
      (∀ bs, bkmt bkh l bs -∗ ⌜length bs = ty_bsize ty⌝ -∗ ⌜pb_reads_ok (syn_pbytes 𝔅) bs⌝ ={E}=∗
        vroot_own (pctx_plug K (Moved ty)) (pctx_vrfn K x₀ ζm (inl (PlaceIn (pctx_get K x₀))))
          D tid v) -∗ Φ #l) -∗
    WP pctx_vexpr K p @ E {{ Φ }}.
  Proof.
    rename select (PctxMovable K) into HM.
    iIntros (HE Hp Hwf) "#LFT #PROPH #UNIQ £ #⧖ Own HΦ".
    have [? Hto] := pctx_movable_wf_to K ty HM.
    have Hok : lty_hok K (Moved ty) by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    have Hu : pctx_uend K = None by apply (pctx_gmovable_uend K true), HM.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    iAssert (True &&{↑NllftG}&&> @[pctx_olft K false])%I as "#Gu".
    { by iApply pctx_olft_movable_guard. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 2)) with "£") as "[£a £]";
      [have := pctx_vacc_cred_le K D; nia|].
    (* The access is exclusive unless the frame sees the bytes of the hole as shared with a
       valid sibling. *)
    set xb := negb (pctx_xseen K) || pctx_uexcl K.
    iMod (vroot_bacc_olft_m xb K (OfTy ty) _ _ _ _ _ _ _ True%I with "LFT PROPH UNIQ Gu [//] £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & Wf) & H & P & #UI & Cl)";
      [rewrite /xb; destruct (negb (pctx_xseen K) || pctx_uexcl K);
         [exact hole_xhook_excl|exact hole_xhook_shared]|
       done|done|by rewrite prfn_pmeta_inl|solve_lshape|
       rewrite /hole_xpre /PctxUExcl /xb; destruct (pctx_xseen K), (pctx_uexcl K); simpl; try done;
         intros _ _; split; [done|left; split_and!; done]|].
    have Hbkx : bkh ≠ [] → pctx_xseen K ∧ ¬ pctx_uexcl K.
    { intros Hne. rewrite /xb in Hbk. destruct (pctx_xseen K), (pctx_uexcl K); simpl in Hbk;
        try (by exfalso; apply Hne, Hbk). split; [done|by intros ?]. }
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    have Hm := pctx_hmode_le K 0. set mh := pctx_hmode K 0.
    iEval (cbn [hole_bown ltype_obownb lty_pat lty_rfn leaf_bownb]) in "H".
    iDestruct "H" as (bπ Htπh ? fbs0 -> Hb) "[Pt1 Gho1]".
    iDestruct (lc_weaken mh with "£") as "£"; [lia|].
    iMod (lc_fupd_elim_laterN with "£ Gho1") as "Gho1".
    iDestruct (bkfrz_pbrel with "Pt1") as %Hwit.
    iDestruct (bkfrz_aligned with "Pt1") as %Hal.
    have Hag : pctx_bagree K x₀ fbs0.
    { apply (proj1 Hagr); [intros k π; by rewrite prfn_bmask_inl|]. intros π. by rewrite Htπh Hb. }
    iApply (wp_wand with "[P G']").
    { iApply (wp_pctx_vbptrs E K (lty_size (OfTy ty)) G' x₀ bss p True%I with "[G'] P").
      - etrans; [|exact HE]. apply lazyE_NllftG.
      - by eapply pctx_mok_of_wf.
      - iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "(-> & _ & G' & P)".
    iApply ("HΦ" with "[%] [//] Wf [Pt1] Gho1"); [done|by iExists fbs0; iFrame "Pt1"|].
    iIntros (bs) "Hbs %Hlen %Hrd".
    iMod ("Cl" $! (Moved ty) (inl (PlaceIn (pctx_get K x₀))) dh gh D [] 1%Qp True%I None tπh
      with "[%] [%] [%] [%] [%] [%] [%] [%] [%] [%] [] [] ⧖ G' P [] [Hbs]") as "(Own & _ & _)".
    { done. }
    { done. }
    { done. }
    { intros ??. by rewrite app_nil_r. }
    { done. }
    { apply lty_rok_in. }
    { solve_lshape. }
    { lia. }
    { apply hole_ok_same. }
    { rewrite /hole_xcond /xb. destruct (pctx_xseen K), (pctx_uexcl K); simpl;
        first [by intros _; left; split|by intros _; rewrite !slty_excl_forget|by intros []]. }
    { iApply prfn_sem_sized. apply sized. }
    { iLeft. iPureIntro. split; apply list_subseteq_nil. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obownb]. rewrite /moved_bleafb.
      iExists bs, fbs0. iSplit; [iPureIntro; intros π; by rewrite Htπh Hb|].
      iSplit; [done|]. iSplitL "Hbs"; [by iFrame|]. iPureIntro.
      split_and!; [done|apply sized|]. by destruct (pctx_hinv K false). }
    by iFrame.
  Qed.

  (** Moving the value out of the leaf [OfTy ty] at the hole of [K], at a position it can be
      moved out of ([PctxMovable]: below no shared reference or resolved unique borrow, and
      every unique borrow on the path followed by an opened node before the hole,
      [pctx_movable_wf_to]; e.g. any owned path of fields, sum payloads and owned pointers).
      The instruction is a typed [Load] ([!ᵐ{ty_mty ty}], [read_move]) at the address of the
      hole; the value may contain cells, which are moved with it ([val_cells]), except below
      an unfolded union whose field has the hole in its region and has a valid sibling
      ([PctxMoveOk K]: [PctxMoveNoCell K] or [PctxUExcl K]). The leaf
      becomes moved-out ([Moved ty]: its bytes are kept, plain, those of the moved value); the value of the place does
      not change (the value of a moved-out leaf is irrelevant). The lifetimes of [ty] are
      alive (the moved value is used). *)
  Lemma type_move_place_instr {𝔅 𝔄} `{!Sized 𝔅} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} `{!PctxMovable K}
      `{!PctxMoveOk K} (ty: type 𝔅) :
    lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (!ᵐ{(ty_mty ty)} (pctx_vexpr K p))
      (λ v, +[v ◁ᵥ ty; p ◁ₗ pctx_plug K (Moved ty)])
      (λ post '-[x], post -[pctx_get K x.1; x]).
  Proof.
    intros Alv. have [? Hto] := pctx_movable_wf_to K ty _. intros tid post mask iκs [x []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Tp & _) Obs".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    destruct x as [x₀ ζm]. rewrite /read_move.
    iDestruct "Tp" as (v Hp) "Tp". iEval (rewrite vplace_own_open) in "Tp".
    iDestruct "Tp" as (Hwf D) "(#⧖ & ⧗p & Own)".
    have Hwf' : lty_wf (pctx_plug K (Moved ty)) by apply (lty_wf_plug_to K (OfTy ty) (Moved ty)).
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [solve_ndisj|].
    iIntros "£ #⧖S".
    iDestruct (lc_weaken ((3 * D + 5) + 1 + S D) with "£") as "[[£ £1] £c]";
      [rewrite /advance_credits; nia|].
    wp_bind (pctx_vexpr K p).
    have HE : lazyE ⊆ ⊤ ∖ ↑advN by solve_lazyE.
    iApply (wp_vplace_macc _ K ty x₀ ζm D tid p v _ HE Hp Hwf with "LFT PROPH UNIQ £ ⧖ Own").
    iIntros (l dh gh bkh [Hdh Hgh] Hbkx) "#Wf (%B & _ & Pt1) Gho1 Cl".
    iApply wp_fupd.
    destruct bkh as [|γ bk].
    - (* At the backend of the root: the cells are moved out with the value. *)
      iDestruct (bytes_frz_own with "Pt1") as "Pt1".
      iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
      iApply (wp_bytes_own_move _ ty l _
        (llctx_interp L ∗ ty.(ty_gho_own) (pctx_get K x₀) dh gh tid)%I
        with "[$GC $£1 $Pt1 L Gho1 £c]"); [solve_ndisj| |].
      { iIntros (fv' w' Hfv' Hag'). iDestruct (lc_weaken (S gh) with "£c") as "£c"; [lia|].
        iApply (ty_check_upd with "LFT [] L £c Gho1"); [solve_ndisj|done|done|].
        iIntros (_). iApply "Alv". }
      iIntros "!>" (vw fv bs) "(%Hfv & Hc & Hbs & %Hlen & %Hrd & L & Gho1)".
      iMod ("Cl" with "Hbs [//] [//]") as "Own".
      iModIntro. iExists -[pctx_get K x₀; (x₀, ζm)]. iFrame "L I Obs".
      iSplitR "Own ⧗p".
      { iExists _. iSplit; [by rewrite eval_path_of_val|]. iExists vw, D, fv. iSplit; [done|].
        iFrame "Hc ⧖". iDestruct (ty_gho_own_depth_mono _ dh gh D D with "Gho1") as "[$ _]"; lia. }
      iSplit; [|done]. iExists v. iSplit; [done|].
      iApply (vplace_own_close K (Moved ty) with "⧖ [⧗p]"); [done| |done].
      by rewrite (lty_vnrc_plug_eq K (OfTy ty) (Moved ty)).
    - (* Below an unfolded union: a value without cells, loaded through the storages. *)
      have Hnc : syn_nocell 𝔅 by destruct (Hbkx ltac:(done)); apply (pctx_move_ok_nocell K).
      iApply (wp_wand with "[Pt1 L Gho1 £c]").
      { iApply (wp_bkfrz_load_nocell _ _ _ _ _ _
          (llctx_interp L ∗ ty.(ty_gho_own) (pctx_get K x₀) dh gh tid)%I with "Wf Pt1");
          [solve_ndisj|done|].
        iIntros (w0 Hw0). iDestruct (lc_weaken (S gh) with "£c") as "£c"; [lia|].
        iApply (ty_check_upd_val with "LFT [] L £c Gho1"); [solve_ndisj|done|].
        iIntros (_). iApply "Alv". }
      iIntros (w) "(%w0 & %bs & [-> %Hw0] & Hbs & (%Hfb & %Hlen & %Hrd) & L & Gho1)".
      iMod ("Cl" with "Hbs [//] [//]") as "Own".
      iModIntro. iExists -[pctx_get K x₀; (x₀, ζm)]. iFrame "L I Obs".
      iSplitR "Own ⧗p".
      { iExists _. iSplit; [by rewrite eval_path_of_val|]. rewrite val_own_val //. iExists D.
        iSplit; [done|]. iFrame "⧖". iDestruct (ty_gho_own_depth_mono _ dh gh D D with "Gho1") as "[$ _]"; lia. }
      iSplit; [|done]. iExists v. iSplit; [done|].
      iApply (vplace_own_close K (Moved ty) with "⧖ [⧗p]"); [done| |done].
      by rewrite (lty_vnrc_plug_eq K (OfTy ty) (Moved ty)).
  Qed.
End typing.
