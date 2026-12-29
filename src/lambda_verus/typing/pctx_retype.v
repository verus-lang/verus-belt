(** * Retyping the rest of a place at byte trees

  For a context without sums ([pctx_no_sum]: fields of structs without an unsized tail and owned
  pointers) and a sized hole: the rest of a place ([pctx_obgown]) at a new hole of another type of
  the same layout ([pctx_retype], [pctx_reset]), when the new tree of the hole keeps the bytes of
  the old one but for its new byte prophecies ([hole_kcond]). The masks of the retyped context
  are those of the context outside the slot of the hole ([prfn_bmask_retype]). *)

From iris.proofmode Require Import proofmode.
From lrust.lang Require Import proofmode.
From lrust.typing Require Import lpath bytes_layout bytes_exact bown_obs slice_ty union uniq_util bmask_plug pctx_tree.
Set Default Proof Using "Type".
Open Scope nat_scope.

Section pctx_retype.
  Context `{!typeG Σ}.
  Lemma pctx_hole_offset_reset {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) x (y: ~~𝔅') :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    pctx_hole_offset (pctx_retype K 𝔅') (pctx_reset K x y) = pctx_hole_offset K x.
  Proof.
    induction K in x |- *; simpl; try destr_tail; intros Hn Hs Hk; try done.
    rewrite papp_sepr /= IHK //. f_equal. rewrite /struct_goffset. by rewrite struct_offset_retype.
  Qed.

  Lemma pctx_in_region_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → pctx_in_region (pctx_retype K 𝔅') = pctx_in_region K.
  Proof. induction K; simpl; try destr_tail; intros Hn; try done; by apply IHK. Qed.

  Lemma syn_bsize_root_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    syn_bsize (pctx_root K 𝔅') = syn_bsize 𝔄.
  Proof. intros Hn Hs Hk. by apply (proj1 (proj1 (syn_layout_eq _ _) (pctx_root_layout K 𝔅' Hn Hs Hk))). Qed.

  (** The masks of a retyped context: outside the slot of the hole, those of the context. *)
  Lemma prfn_bmask_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) x (y: ~~𝔅') ζm q (r: prfn 𝔅) (r': prfn 𝔅') n π :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    (pctx_in_region K → pctx_hfits K x ζm q (prfn_pmeta r)) →
    prfn_bmask (pctx_rfn (pctx_retype K 𝔅') (pctx_reset K x y) ζm q r') n π =
      if pctx_in_region K then
        list_inserts (pctx_hole_offset K x) (prfn_bmask r' (pctx_hslot K x (prfn_pmeta r) n) π)
          (prfn_bmask (pctx_rfn K x ζm q r) n π)
      else prfn_bmask (pctx_rfn K x ζm q r) n π.
  Proof.
    intros Hn Hs Hk Hf. revert Hn Hf.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' ? n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn' ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in x, ζm, q, n, r, r', Hs, Hk |- *;
      intros Hn Hf; simpl in Hn; try done.
    - simpl. rewrite list_inserts_full //. by rewrite !length_prfn_bmask.
    - (* a field *)
      destruct u; [done|].
      have Hf' : pctx_in_region K → pctx_hfits K (phd (psepr x)) ζm (fcode (length 𝔄lb) ++ q) (prfn_pmeta r).
      { intros Hreg. by destruct (Hf Hreg) as (_ & _ & ?). }
      cbn [pctx_retype pctx_reset pctx_rfn pctx_in_region pctx_hole_offset pctx_hslot prfn_bmask].
      rewrite papp_sepl papp_sepr /=.
      rewrite !pmap_app /= !plist_to_list_app_cons.
      rewrite /fslot /= struct_offsets_retype // syn_bsize_root_retype //.
      have IH' := IH (phd (psepr x)) ζm _ r r' (syn_bsize 𝔄f) Hs Hk Hn Hf'. simpl in IH'.
      rewrite IH'.
      set ma := plist_to_list (pmap _ (fields_rfn ζm q lb 0 (psepl x))).
      have Hma : length ma = length 𝔄lb by rewrite /ma length_plist_to_list.
      have Ho : struct_offsets L (𝔄lb ++ 𝔄f :: 𝔄la) !! length ma =
          Some (struct_offset L (𝔄lb ++ 𝔄f :: 𝔄la) (length 𝔄lb)).
      { rewrite Hma. apply struct_offset_lookup. rewrite length_app /=. lia. }
      set mk := prfn_bmask (pctx_rfn K (phd (psepr x)) ζm (false :: replicate (length 𝔄lb) true ++ q) r) (syn_bsize 𝔄f) π.
      destruct (pctx_in_region K) eqn:Hreg; [|done].
      destruct (Hf (Is_true_eq_left _ Hreg)) as (Hfit & Hd & _).
      have Hdm : ∀ j o' m'', j < length ma → zip (struct_offsets L (𝔄lb ++ 𝔄f :: 𝔄la)) ma !! j = Some (o', m'') →
          o' + length m'' ≤ struct_offset L (𝔄lb ++ 𝔄f :: 𝔄la) (length 𝔄lb) ∨
          struct_offset L (𝔄lb ++ 𝔄f :: 𝔄la) (length 𝔄lb) + length mk ≤ o'.
      { intros j o' m'' Hj Hz. rewrite /mk length_prfn_bmask. apply (Hd j); [lia|].
        rewrite lookup_zip_with in Hz. rewrite lookup_zip_with -(length_pmap_bmask false _ π).
        change (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) ?pm) with (struct_offsets L (𝔄lb ++ 𝔄f :: 𝔄la)).
        destruct (struct_offsets L (𝔄lb ++ 𝔄f :: 𝔄la) !! j); [|done]. simpl in Hz |- *.
        rewrite list_lookup_fmap -/ma. destruct (ma !! j); [|done]. simpl in Hz |- *.
        by injection Hz as -> ->. }
      rewrite (fill_fields_replace_mid _ ma _ mk _ _ _ Ho); [|by rewrite length_inserts|done].
      rewrite list_inserts_nest; [|by rewrite !length_prfn_bmask].
      rewrite fill_fields_self_mid //.
  Qed.

  (** The marks of the hole seen from the root of a context without sums are those of the hole. *)
  Lemma pctx_rmk_no_sum {𝔅 𝔄} (K: pctx 𝔅 𝔄) mk : pctx_no_sum K → pctx_rmk K mk = mk.
  Proof. induction K; simpl; try destruct u; try done. Qed.

  Lemma pad_own_at_sizes l offsets ms ms' sz bs :
    mty_size <$> ms = mty_size <$> ms' → pad_own_at l (zip offsets ms) sz bs = pad_own_at l (zip offsets ms') sz bs.
  Proof.
    intros Hs. have Hin : ∀ i, in_field (zip offsets ms) i ↔ in_field (zip offsets ms') i.
    { intros i. rewrite /in_field. revert ms ms' Hs.
      induction offsets as [|o offsets IH]; intros [|m ms] [|m' ms'] Hs; simplify_eq/=;
        try (split; intros (? & Hf & _); by apply elem_of_nil in Hf).
      split; intros (f & [->|Hf]%elem_of_cons & Hi); simpl in *.
      - exists (o, m'). split; [by left|]. simpl. by rewrite -H.
      - destruct (proj1 (IH ms ms' H0) (ex_intro _ f (conj Hf Hi))) as (f' & ? & ?).
        exists f'. split; [by right|done].
      - exists (o, m). split; [by left|]. simpl. by rewrite H.
      - destruct (proj2 (IH ms ms' H0) (ex_intro _ f (conj Hf Hi))) as (f' & ? & ?).
        exists f'. split; [by right|done]. }
    rewrite /pad_own_at. f_equal. f_equal. fun_ext=> i. fun_ext=> b.
    destruct (decide (in_field (zip offsets ms) i)), (decide (in_field (zip offsets ms') i)); naive_solver.
  Qed.

  Lemma struct_vpad_at_retype {𝔅 𝔄lb 𝔄 𝔄la} (K: pctx 𝔅 𝔄) 𝔅' L pm pm' l bs :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    struct_vpad_at L false (𝔄lb ++ pctx_root K 𝔅' :: 𝔄la) pm' l bs =
      struct_vpad_at L false (𝔄lb ++ 𝔄 :: 𝔄la) pm l bs.
  Proof.
    intros Hn Hs Hk. have Hl := pctx_layout_fields (𝔄lb:=𝔄lb) (𝔄la:=𝔄la) K 𝔅' Hn Hs Hk.
    rewrite /struct_vpad_at /struct_fields (struct_offsets_layout L _ _ Hl) (struct_size_layout L _ _ Hl).
    rewrite (pad_own_at_sizes _ _ _ (syn_mty <$> 𝔄lb ++ 𝔄 :: 𝔄la)); [|by apply syn_layouts_eq in Hl as [-> _]].
    by destruct (proj1 (syn_layout_eq _ _) (syn_layout_struct L _ _ Hl)) as [_ ->].
  Qed.

  Lemma pctx_root_sized_nohole {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' :
    pctx_no_sum K → pctx_holeb K = false → syn_sized (pctx_root K 𝔅').
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  Lemma pctx_sized_nohole {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_no_sum K → pctx_holeb K = false → syn_sized 𝔄.
  Proof. destruct K; simpl; try done. by destruct u. Qed.

  (** In a region without pointer step, the root tree of a frame without sums has the size of
      the root (given the size of the hole when the frame is the hole). *)
  Lemma pctx_obgown_len_in_region {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh tπ d g tid l :
    pctx_no_sum K → (pctx_holeb K = true → ∀ π, length (bt_bytes (tπh π)) = syn_bsize 𝔅) →
    pctx_obgown o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_in_region K → ∀ π, length (bt_bytes (tπ π)) = syn_bsize 𝔄⌝.
  Proof.
    destruct K as [|? ? ? ? L u lb K la| | | | | | | | | | | |Ba Aa ka Hka tya wa Ka| ]; simpl; intros Hns Hh; try done;
      try (iIntros "_"; by iPureIntro).
    - iIntros ([-> _]). iPureIntro. intros _. by apply Hh.
    - destruct u; [done|]. iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & _ & _ & _ & _ & P)".
      iDestruct "P" as "[[%Hb _] _]". iPureIntro. intros _ π.
      by rewrite Htπ /struct_tree bt_bytes_fill length_fmap Hb.
  Qed.

  (** The facts of the root of a retyped context without sums, from those of the context, when
      the facts of the new hole follow from those of the old one. *)
  (** The alignment of [vptr_okm] is that of the block of an owned pointee ([syn_malign]). *)
  Lemma vptr_okm_malign 𝔄 l pm :
    vptr_okm 𝔄 l pm ⊣⊢ ⌜thin_ptr_aligned l (syn_malign 𝔄 pm)⌝ ∗ pm_vtable_own pm.
  Proof.
    rewrite /vptr_okm /syn_malign. destruct (syn_sized 𝔄) eqn:Hs; [|done].
    have Hk : syn_kind 𝔄 ≠ MKVtable. { rewrite syn_kind_sized; [done|by rewrite Hs]. }
    by rewrite (lm_vmty_aligned_nodyn 𝔄 l pm Hk).
  Qed.

  Lemma vptr_okm_malign_eq 𝔄 𝔅 l pm :
    syn_malign 𝔅 pm = syn_malign 𝔄 pm → vptr_okm 𝔄 l pm -∗ vptr_okm 𝔅 l pm.
  Proof. intros H. rewrite !vptr_okm_malign H. by iIntros "$". Qed.

  Lemma pctx_root_okm_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' l pm :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    (∀ l pm, oroot_okm 𝔅 l pm →
      oroot_okm 𝔅' l pm ∧ syn_msize 𝔅' pm = syn_msize 𝔅 pm ∧ syn_sized 𝔅' = syn_sized 𝔅 ∧
        syn_malign 𝔅' pm = syn_malign 𝔅 pm) →
    oroot_okm 𝔄 l pm →
    oroot_okm (pctx_root K 𝔅') l pm ∧ syn_msize (pctx_root K 𝔅') pm = syn_msize 𝔄 pm ∧
      syn_sized (pctx_root K 𝔅') = syn_sized 𝔄 ∧ syn_malign (pctx_root K 𝔅') pm = syn_malign 𝔄 pm.
  Proof.
    intros Hn Hs Hk Hok' Hok. destruct (pctx_holeb K) eqn:Hh.
    - destruct K; try done. by apply Hok'.
    - have HzA := pctx_sized_nohole K Hn Hh. have HzB := pctx_root_sized_nohole K 𝔅' Hn Hh.
      have [Hb _] := proj1 (syn_layout_eq _ _) (pctx_root_layout K _ Hn Hs Hk).
      have Hss : syn_sized (pctx_root K 𝔅') = syn_sized 𝔄.
      { move: HzA HzB. destruct (syn_sized 𝔄), (syn_sized (pctx_root K 𝔅')); done. }
      have [_ Ha] := proj1 (syn_layout_eq _ _) (pctx_root_layout K _ Hn Hs Hk).
      rewrite !syn_msize_sized // !syn_malign_sized // Hb Ha Hss. split; [|done].
      destruct Hok as (Hr & _ & Hkd). rewrite syn_msize_sized // in Hr.
      rewrite /oroot_okm syn_msize_sized // Hb (pctx_root_kind K 𝔅') //.
      split_and!; [done|by left|done].
  Qed.

  (** The slot of the hole of a frame without sums below a pointer to a root of [nb] bytes. *)
  Lemma pctx_obgown_slot {iv: bool} {o v: bool} {𝔅 𝔄} (K: pctx 𝔅 𝔄) n pm m x ζm q r tπh Xh bkh tπ d g tid l nb :
    pctx_no_sum K → pctx_swf K → pctx_tpmok K → pm = syn_pmeta (pctx_get K x) →
    (∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)) →
    oroot_okm 𝔄 l (pctx_rpmeta K x pm) → (∀ π, length (bt_bytes (tπ π)) = nb) →
    pctx_obgown o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ⌜pctx_in_region K → pctx_hfits K x ζm q pm ∧ ∀ π, pctx_hslot K x pm nb = length (bt_bytes (tπh π))⌝.
  Proof.
    intros Hn Hsw Htm -> Hhl Hok Hnb. destruct (pctx_holeb K) eqn:Hh.
    - destruct K; try done. simpl. iIntros ([-> _]). iPureIntro. intros _. split; [done|].
      intros π. by rewrite Hnb.
    - have HzA := pctx_sized_nohole K Hn Hh. iIntros "H".
      iDestruct (pctx_obgownb_in with "H") as %Hin.
      iDestruct (pctx_obgown_len_in_region with "H") as %HlK; [done|by rewrite Hh|].
      iPureIntro. intros Hreg. destruct Hok as [Hv _].
      rewrite syn_msize_sized // -(syn_vbsize_sized x) // in Hv.
      destruct (pctx_hfits_valid K x ζm q l Hreg Hin Hsw Htm Hv) as (Hf & _ & Hsl).
      split; [done|]. intros π. rewrite -(Hnb π) (HlK Hreg π) -(syn_vbsize_sized x) // Hsl Hhl //.
  Qed.

  (** The keep condition for a hole of another type. *)
  Definition hole_kcond {𝔅 𝔅'} (r: prfn 𝔅) (r': prfn 𝔅') (tπh tπh': proph btree) : Prop :=
    ∀ π, bt_bytes (tπh' π) = bover (prfn_bmask r' (length (bt_bytes (tπh π))) π) (bt_bytes (tπh π)) ∧
      bmask_incl (prfn_bmask r (length (bt_bytes (tπh π))) π) (prfn_bmask r' (length (bt_bytes (tπh π))) π).

  Lemma hole_kcond_len {𝔅 𝔅'} (r: prfn 𝔅) (r': prfn 𝔅') tπh tπh' :
    hole_kcond r r' tπh tπh' → ∀ π, length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π)).
  Proof. intros H π. destruct (H π) as [H1 _]. by rewrite H1 length_bover. Qed.

  (** The condition on a new hole of another type: keep ([ob = None], [hole_kcond]) or write
      the bytes [fb] ([ob = Some fb]: the new tree has the bytes [fb], overlaid with the new
      byte prophecies). *)
  Definition hole_rcond {𝔅 𝔅'} (ob: option (list fbyte)) (r: prfn 𝔅) (r': prfn 𝔅')
      (tπh tπh': proph btree) : Prop :=
    (match ob with
    | None => hole_kcond r r' tπh tπh'
    | Some fb => ∀ π, bt_bytes (tπh' π) = prfn_breg r' fb π ∧ length fb = length (bt_bytes (tπh π))
    end) ∧ hole_rpin ob r tπh tπh'.

  Lemma hole_rcond_len {𝔅 𝔅'} ob (r: prfn 𝔅) (r': prfn 𝔅') tπh tπh' :
    hole_rcond ob r r' tπh tπh' → ∀ π, length (bt_bytes (tπh' π)) = length (bt_bytes (tπh π)).
  Proof.
    intros [H _]. destruct ob as [fb|]; [|by apply (hole_kcond_len r r')].
    intros π. destruct (H π) as [-> ?]. by rewrite prfn_breg_length.
  Qed.

  (** The pins of a box whose region (root tree [tπ'], recorded bytes [bs]) is retyped at the hole
      of [K] ([hole_rcond]; [tπ''] the new root tree): the new root tree is pinned to the new
      recorded bytes [bs']. *)
  Lemma bpins_retype {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) (y0: ~~𝔄) (y: ~~𝔅') ζm q0 pm bs bs' ob
      (r: prfn 𝔅) (r': prfn 𝔅') tπh tπh' tπ' tπ'' :
    pctx_swf K → pctx_tpmok K → pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 →
    syn_kind 𝔅' = syn_kind 𝔅 → prfn_pmeta r = pm → prfn_pmeta r' = pm →
    hole_rcond ob r r' tπh tπh' →
    (pctx_in_region K → pctx_hfits K y0 ζm q0 pm ∧
      ∀ π, pctx_hslot K y0 pm (length bs) = length (bt_bytes (tπh π))) →
    (∀ π, bt_bytes (tπ' π) = prfn_breg (pctx_rfn K y0 ζm q0 r) bs π) →
    (∀ π, bmark_ok (bt_marks (tπ' π)) bs) →
    pctx_mplug K y0 ζm q0 r pm (length bs) tπh →
    (pctx_in_region K → ∀ π, pctx_hole_offset K y0 + length (bt_bytes (tπh π)) ≤ length (bt_bytes (tπ' π)) ∧
      list_inserts (pctx_hole_offset K y0) (bt_bytes (tπh π)) (bt_bytes (tπ' π)) = bt_bytes (tπ' π)) →
    (pctx_in_region K → ∀ π,
      list_inserts (pctx_hole_offset K y0) (pctx_rmk K (bt_marks (tπh π))) (bt_marks (tπ' π)) = bt_marks (tπ' π)) →
    (∀ π, bt_bytes (tπ'' π) = if pctx_in_region K then
        list_inserts (pctx_hole_offset K y0) (bt_bytes (tπh' π)) (bt_bytes (tπ' π)) else bt_bytes (tπ' π)) →
    (∀ π, bt_marks (tπ'' π) = if pctx_in_region K then
        list_inserts (pctx_hole_offset K y0) (pctx_rmk K (bt_marks (tπh' π))) (bt_marks (tπ' π)) else bt_marks (tπ' π)) →
    bs' = (if pctx_in_region K then
        (match ob with Some fb => list_inserts (pctx_hole_offset K y0) fb bs | None => bs end) else bs) →
    (∀ π, bt_bytes (tπ'' π) = prfn_breg (pctx_rfn (pctx_retype K 𝔅')
      (pctx_xset (pctx_retype K 𝔅') (pctx_reset K y0 y) ob) ζm q0 r') bs' π) ∧
    (∀ π, bmark_ok (bt_marks (tπ'' π)) bs') ∧
    pctx_mplug (pctx_retype K 𝔅') (pctx_xset (pctx_retype K 𝔅') (pctx_reset K y0 y) ob) ζm q0 r'
      pm (length bs') tπh'.
  Proof.
    intros Hsw Htm Hn Hs Hk Hpr Hpr' Hc Hsf Hpin Hpin2 Hmp Hself Hmself Hkk Hkm Ex3.
    have Hl := hole_rcond_len _ _ _ _ _ Hc. destruct Hc as [Hc Hrp].
    have [Hsw' _] := pctx_swf_c_retype K 𝔅' Hn.
    have Hbs' : length bs' = length bs.
    { rewrite Ex3. destruct (pctx_in_region K), ob; rewrite ?length_inserts //. }
    have Hlt' : ∀ π, length (bt_bytes (tπ' π)) = length bs by intros π; rewrite Hpin prfn_breg_length.
    have Hfits : pctx_in_region K → pctx_hfits K y0 ζm q0 (prfn_pmeta r).
    { rewrite Hpr. intros H. apply (Hsf H). }
    split; [|split].
    2: { intros π. rewrite (Hkm π) Ex3 pctx_rmk_no_sum //. destruct (pctx_in_region K) eqn:Hreg; [|apply Hpin2].
      destruct (Hself I π) as [Hs1 Hs2].
      apply (bmark_change (pctx_hole_offset K y0) ob bs (bt_bytes (tπ' π))
        (prfn_bmask (pctx_rfn K y0 ζm q0 r) (length bs) π) (bt_marks (tπ' π))
        (bt_bytes (tπh π)) (prfn_bmask r (length (bt_bytes (tπh π))) π) (bt_marks (tπh π))
        (bt_marks (tπh' π))).
      - by rewrite (Hpin π).
      - apply Hpin2.
      - by rewrite length_prfn_bmask.
      - by rewrite length_bt_marks Hlt'.
      - rewrite -(Hlt' π). lia.
      - done.
      - by rewrite -(Hmp (Is_true_eq_left _ Hreg) π r).
      - rewrite -(pctx_rmk_no_sum K (bt_marks (tπh π))) //. by apply Hmself.
      - by rewrite length_prfn_bmask.
      - by rewrite length_bt_marks.
      - by rewrite length_bt_marks Hl.
      - intros fb' Hfb'. destruct ob as [fb|]; [|done]. injection Hfb' as <-. by destruct (Hc π).
      - apply Hrp. }
    - intros π. rewrite /prfn_breg xset_masks // Hbs'.
      rewrite (prfn_bmask_retype K y0 y ζm q0 r r' (length bs) π Hn Hs Hk Hfits).
      rewrite (Hkk π) Ex3. destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2]. rewrite (Hpin π) in Hs1 Hs2. rewrite /prfn_breg in Hs1 Hs2.
        set M := prfn_bmask (pctx_rfn K y0 ζm q0 r) (length bs) π.
        have HMh : list_inserts (pctx_hole_offset K y0) (prfn_bmask r (length (bt_bytes (tπh π))) π) M = M.
        { rewrite /M -(Hmp (Is_true_eq_left _ Hreg) π r) //. }
        rewrite Hpr (proj2 (Hsf I) π) (Hpin π) /prfn_breg -/M.
        destruct ob as [fb|]; simpl in Hc.
        * destruct (Hc π) as [Hh Hfb]. rewrite Hh /prfn_breg -Hfb.
          apply bpin_write; [by rewrite length_prfn_bmask|by rewrite length_prfn_bmask|].
          rewrite length_bover in Hs1. lia.
        * destruct (Hc π) as [Hh Hinc]. rewrite Hh.
          set Mh := prfn_bmask r (length (bt_bytes (tπh π))) π.
          set Mh' := prfn_bmask r' (length (bt_bytes (tπh π))) π.
          have HlMh : length Mh = length (bt_bytes (tπh π)) by apply length_prfn_bmask.
          rewrite -(bpin_keep (pctx_hole_offset K y0) M Mh Mh' bs);
            [|by rewrite length_prfn_bmask|rewrite HlMh; rewrite length_bover in Hs1; lia
             |by rewrite !length_prfn_bmask|done|done].
          rewrite HlMh (list_slice_inserts_self _ _ _ Hs1 Hs2). done.
      + by rewrite (Hpin π).
    - intros Hreg' π r'' Hr''. rewrite pctx_in_region_retype // in Hreg'.
      rewrite !xset_masks // xset_hole_offset Hbs'.
      rewrite (prfn_bmask_retype K y0 y ζm q0 r r'' (length bs) π Hn Hs Hk Hfits).
      rewrite (prfn_bmask_retype K y0 y ζm q0 r r' (length bs) π Hn Hs Hk Hfits).
      destruct (pctx_in_region K) eqn:Hreg; [|done].
      rewrite pctx_hole_offset_reset // (Hl π) Hpr (proj2 (Hsf I) π) list_inserts_twice //.
      by rewrite !length_prfn_bmask.
  Qed.
  (** The rest of a place without sums, retyped at a new hole of the same layout, keeping the
      bytes ([ob = None]) or writing the bytes [fb] into the records above the hole
      ([ob = Some fb]). The facts of the new hole as a root follow from those of the old one.
      The context has no unfolded union, so the exclusive bytes of the hole are not used
      ([Xh'] is any). *)
  Lemma pctx_obgown_retype_gen {iv: bool} {o v: bool} {𝔅 𝔄 𝔅'} (K: pctx 𝔅 𝔄) `{!PctxSwf K} n pm m x
      (y: ~~𝔅') ζm q (r: prfn 𝔅) (r': prfn 𝔅') tπh tπh' Xh Xh' bkh tπ d g tid l {ob} :
    pctx_no_sum K → syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 →
    (∀ l pm, oroot_okm 𝔅 l pm →
      oroot_okm 𝔅' l pm ∧ syn_msize 𝔅' pm = syn_msize 𝔅 pm ∧ syn_sized 𝔅' = syn_sized 𝔅 ∧
        syn_malign 𝔅' pm = syn_malign 𝔅 pm) →
    prfn_pmeta r = pm → prfn_pmeta r' = pm → pm = syn_pmeta (pctx_get K x) →
    (∀ π, length (bt_bytes (tπh π)) = syn_vbsize (pctx_get K x)) →
    hole_rcond ob r r' tπh tπh' →
    pctx_obgown o v iv K n pm m x ζm q r tπh Xh bkh tπ d g tid l ⊢
    ∃ tπ', pctx_obgown o v iv (pctx_retype K 𝔅') n pm m
        (pctx_xset (pctx_retype K 𝔅') (pctx_reset K x y) ob) ζm q r' tπh' Xh' bkh tπ' d g tid l ∗
      ⌜∀ π, bt_bytes (tπ' π) = if pctx_in_region K then
          list_inserts (pctx_hole_offset K x) (bt_bytes (tπh' π)) (bt_bytes (tπ π))
        else bt_bytes (tπ π)⌝ ∗ ⌜pctx_rmarks K x tπh' tπ tπ'⌝.
  Proof.
    rename select (PctxSwf K) into HW. destruct HW as [Hsw Htm]. rewrite /pctx_rmarks.
    intros Hn Hs Hk Hok' Hpr Hpr' Hpm Hhl Hc. have Hl := hole_rcond_len _ _ _ _ _ Hc.
    destruct Hc as [Hc Hrp].
    revert Hn Hpm Hhl.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la|𝔅 𝔄' bo n' K IH|𝔅 𝔄l EL tyl i w K IH|𝔅 𝔄' κ K IH|
      𝔅 𝔄' κ K IH|𝔅 𝔄' κ K IH|𝔅 𝔄s K IH r0 px|𝔅 𝔄s l0 K IH px|𝔅 𝔄s w K IH|𝔅 𝔄s na Hn' ty K IH|
      𝔅 𝔄l UL tyl os i w K IH|? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s lt0 pxS wS K IH] in iv, Hsw, Htm, v, m, x, q, r, r', tπh, tπh', d, l, tπ,
      Hs, Hk, Hok', Hpr, Hpr', Hc, Hrp, Hl |- *;
      intros Hn Hpm Hhl; simpl in Hsw, Htm, Hn; try (match type of Htm with pctx_nend _ ∧ _ => destruct Htm as [Hnend Htm] end); try done.
    - iIntros ([-> ->]). iExists tπh'. iSplit; [by destruct ob|]. iSplit; iPureIntro; intros π; simpl;
        rewrite list_inserts_full //. by rewrite !length_bt_marks Hl.
    - (* a field *)
      destruct u; [done|]. destruct Htm as [Htp Htm]. set y0 := phd (psepr x).
      have Ex : pctx_xset (pctx_retype (GPField L false lb K la) 𝔅') (pctx_reset (GPField L false lb K la) x y) ob =
          papp (Xl:=𝔄lb) (Yl:=pctx_root K 𝔅' :: 𝔄la) (psepl x)
            (pctx_xset (pctx_retype K 𝔅') (pctx_reset K y0 y) ob -:: ptl (psepr x)).
      { destruct ob; simpl; [by rewrite papp_sepl papp_sepr /=|done]. }
      iIntros "(%tπsb & %tπk & %tπsa & %bs & %Htπ & %Hf & Fb & Kf & Fa & P)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (fields_bnode_length with "Fb") as %Hnb.
      iDestruct (IH with "Kf") as (tπk') "(Kf & %Hkk & %Hkm)"; [done..|].
      have Hlk : ∀ π, length (bt_bytes (tπk' π)) = length (bt_bytes (tπk π)).
      { intros π. rewrite Hkk. destruct (pctx_in_region K); [by rewrite length_inserts|done]. }
      iExists (struct_tree (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin) (tπsb ++ tπk' :: tπsa) bs).
      have Ho := struct_offsets_retype (𝔄lb:=𝔄lb) (𝔄la:=𝔄la) K 𝔅' L Hn Hs Hk.
      have Ho1 := struct_offset_retype (𝔄lb:=𝔄lb) (𝔄la:=𝔄la) K 𝔅' L (length 𝔄lb) Hn Hs Hk.
      iSplitL.
      { rewrite Ex. cbn [pctx_retype pctx_obgownb]. rewrite papp_sepl papp_sepr.
        iExists tπsb, tπk', tπsa, bs.
        change (struct_goffsets L false ?l ?pm) with (struct_offsets L l).
        change (struct_goffset L false ?l ?pm ?j) with (struct_offset L l j).
        rewrite Ho Ho1. cbn [phd ptl]. iFrame "Fb Fa Kf".
        iSplit; [done|]. iSplitR; last first.
        { cbn [struct_vpad_atb]. rewrite (struct_vpad_at_retype K 𝔅' L (pctx_rpmeta (PField L lb K la) x pm)) //. }
        iPureIntro. intros π.
        destruct (Hf π) as [Hf1 Hd]. rewrite Hlk. split; [done|].
        intros j o' t Hj Hoj Ht. rewrite Hlk. by apply (Hd j o' t). }
      iSplit; last first.
      { iPureIntro. intros π. destruct (Hf π) as [Hf1 Hd].
        have Ho2 : struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin !! length ((λ tπ, tπ π) <$> tπsb) =
            Some (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin (length 𝔄lb)).
        { rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
        set T := bt_marks (struct_tree (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin) (tπsb ++ tπk :: tπsa) bs π).
        have Hrep : bt_marks (struct_tree (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin) (tπsb ++ tπk' :: tπsa) bs π) =
            list_inserts (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin (length 𝔄lb)) (bt_marks (tπk' π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_mreplace. }
        have Hid : T = list_inserts (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin (length 𝔄lb)) (bt_marks (tπk π)) T.
        { rewrite /T /struct_tree !fmap_app !fmap_cons. by apply bt_fill_mreplace. }
        have HT : bt_marks (tπ π) = T by rewrite Htπ.
        have HlT : length T = length bs by rewrite /T length_bt_marks /struct_tree bt_bytes_fill length_fmap.
        rewrite Hrep HT (Hkm π).
        cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
        + destruct (Hself I π) as [Hs1 Hs2].
          change (struct_goffset L false _ _ (length 𝔄lb)) with (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) in Hf1.
          apply ins_change_step; [rewrite length_bt_marks HlT; lia|by rewrite -Hid|rewrite length_pctx_rmk !length_bt_marks Hl; lia].
        + by rewrite -Hid. }
      iPureIntro. intros π. destruct (Hf π) as [Hf1 Hd].
      set T := bt_bytes (struct_tree (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin) (tπsb ++ tπk :: tπsa) bs π).
      have Hrep : bt_bytes (struct_tree (struct_goffsets L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin) (tπsb ++ tπk' :: tπsa) bs π) =
          list_inserts (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin (length 𝔄lb)) (bt_bytes (tπk' π)) T.
      { rewrite /T /struct_tree !fmap_app !fmap_cons. apply bt_fill_replace; [|done|done].
        rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      have Hid : T = list_inserts (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) PMThin (length 𝔄lb)) (bt_bytes (tπk π)) T.
      { rewrite /T /struct_tree !fmap_app !fmap_cons. apply bt_fill_replace; [|done|done].
        rewrite length_fmap Hnb. apply struct_goffset_lookup. rewrite length_app /=. lia. }
      have HT : bt_bytes (tπ π) = T by rewrite Htπ.
      rewrite Hrep HT (Hkk π).
      cbn [pctx_in_region pctx_hole_offset]. destruct (pctx_in_region K) eqn:Hreg.
      + destruct (Hself I π) as [Hs1 Hs2].
        change (struct_goffset L false _ _ (length 𝔄lb)) with (struct_goffset L false (𝔄lb ++ 𝔄f :: 𝔄la) (syn_pmeta x) (length 𝔄lb)) in Hf1.
        apply ins_change_step; [rewrite /T /struct_tree bt_bytes_fill length_fmap; lia|by rewrite -Hid|rewrite Hl; lia].
      + by rewrite -Hid.
    - (* an owned pointer *)
      destruct x as [[l' bs] y0].
      have [Hsw' _] := pctx_swf_c_retype K 𝔅' Hn.
      pose bs' := if pctx_in_region K then
        (match ob with Some fb => list_inserts (pctx_hole_offset K y0) fb bs | None => bs end) else bs.
      have Ex : pctx_xset (pctx_retype (GPOwn bo n' K) 𝔅') (pctx_reset (GPOwn bo n' K) ((l', bs), y0) y) ob =
          ((l', bs'), pctx_xset (pctx_retype K 𝔅') (pctx_reset K y0 y) ob).
      { rewrite /bs'. destruct ob; simpl;
          [by rewrite Nat.add_0_r pctx_in_region_retype // pctx_hole_offset_reset|by destruct (pctx_in_region K)]. }
      have Hbs' : length bs' = length bs.
      { rewrite /bs'. destruct (pctx_in_region K), ob; rewrite ?length_inserts //. }
      rewrite Ex. cbn [pctx_retype pctx_obgownb fst snd].
      rewrite xset_rpmeta pctx_rpmeta_reset //.
      iIntros "(%tπ' & Pt & %Hok & #Vp & Fr & %Hd & %Hpin & %Hpin2 & %Hmp & Kf)".
      iDestruct (pctx_obgown_self K with "[//] Kf") as %Hself.
      iDestruct (pctx_obgown_mself K with "[//] Kf") as %Hmself.
      have Hlt' : ∀ π, length (bt_bytes (tπ' π)) = length bs by intros π; rewrite Hpin prfn_breg_length.
      iDestruct (pctx_obgown_slot with "Kf") as %Hsf; [done|done|done|done|done|done|exact Hlt'|].
      destruct (pctx_root_okm_retype K 𝔅' l' (pctx_rpmeta K y0 pm) Hn Hs Hk Hok' Hok) as (Hok2 & Hm2 & Hss & Hal2).
      iDestruct (IH with "Kf") as (tπ'') "(Kf & %Hkk & %Hkm)"; [done..|].
      iExists tπ. iSplitL; [|iSplit; iPureIntro; intros π; done].
      iExists tπ''. iFrame "Kf Pt". iSplit; [done|].
      iSplit; [by iApply (vptr_okm_malign_eq _ _ _ _ Hal2 with "Vp")|].
      iSplitL "Fr"; [rewrite /oroot_frm Hm2 Hss Hal2; done|].
      iSplit; [done|]. iPureIntro.
      apply (bpins_retype K y0 y ζm (false :: q) pm bs bs' ob r r' tπh tπh' tπ' tπ''); first [done|by split].
    - by iIntros "[]".
    - by iIntros "[]".
    - by iIntros "[]".
  Qed.

  Lemma oroot_okm_retype_sized 𝔅 𝔅' :
    syn_layout 𝔅' = syn_layout 𝔅 → syn_kind 𝔅' = syn_kind 𝔅 → syn_sized 𝔅 → syn_sized 𝔅' →
    ∀ l pm, oroot_okm 𝔅 l pm →
      oroot_okm 𝔅' l pm ∧ syn_msize 𝔅' pm = syn_msize 𝔅 pm ∧ syn_sized 𝔅' = syn_sized 𝔅 ∧
      syn_malign 𝔅' pm = syn_malign 𝔅 pm.
  Proof.
    intros Hs Hk Hz Hz' l0 pm0 (Hr & _ & Hkd). have [Hb Ha] := proj1 (syn_layout_eq _ _) Hs.
    rewrite /oroot_okm !syn_msize_sized // in Hr |- *. rewrite Hb Hk.
    split_and!; [done|by left|done|done| |by rewrite !syn_malign_sized].
    move: Hz Hz'. destruct (syn_sized 𝔅), (syn_sized 𝔅'); done.
  Qed.

  Lemma bover_some (bs B: list fbyte) : length bs = length B → bover (Some <$> bs) B = bs.
  Proof.
    intros Hl. apply list_eq=> j. rewrite lookup_bover list_lookup_fmap.
    destruct (bs !! j) eqn:E; destruct (B !! j) eqn:E'; simpl; try done.
    - apply lookup_ge_None_1 in E'. apply lookup_lt_Some in E. lia.
    - apply lookup_ge_None_1 in E. apply lookup_lt_Some in E'. lia.
  Qed.

  (** A new prophetic leaf (its tree at its byte prophecy) satisfies the keep condition. *)
  Lemma hole_kcond_proph {𝔅 𝔅'} (r: prfn 𝔅) x₀ f fb (tπh tπh': proph btree) :
    (∀ π, bt_bytes (tπh' π) = fb π) → (∀ π, length (fb π) = length (bt_bytes (tπh π))) →
    hole_kcond r (inl (PlaceProph (𝔄:=𝔅') x₀ f fb)) tπh tπh'.
  Proof.
    intros Hb Hl π.
    have E : prfn_bmask (𝔄:=𝔅') (inl (PlaceProph x₀ f fb)) (length (bt_bytes (tπh π))) π = Some <$> fb π.
    { destruct 𝔅'; cbn [prfn_bmask]; by rewrite /place_rfn_bmask (fit_length _ _ (Hl π)). }
    rewrite E Hb bover_some ?Hl //. split; [done|].
    intros j b0 Hj. have Hj' : j < length (fb π).
    { rewrite Hl -(length_prfn_bmask r (length (bt_bytes (tπh π))) π). by eapply lookup_lt_Some. }
    destruct (lookup_lt_is_Some_2 _ _ Hj') as [b' Eb]. exists b'. by rewrite list_lookup_fmap Eb.
  Qed.

  Lemma pctx_hfat_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' v :
    pctx_no_sum K → pctx_hfat (pctx_retype K 𝔅') v = pctx_hfat K v.
  Proof. induction K in v |- *; simpl; try done; try destruct u; intros; try done; by apply IHK. Qed.

  Lemma pctx_hinv_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' iv :
    pctx_no_sum K → pctx_hinv (pctx_retype K 𝔅') iv = pctx_hinv K iv.
  Proof. induction K in iv |- *; simpl; try done; try destruct u; intros; try done; by apply IHK. Qed.

  Lemma pctx_thin_ptr_bset {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x o fb l :
    pctx_owned K → pctx_no_sum K → pctx_thin_ptr K n (pctx_bset K x o fb) l = pctx_thin_ptr K n x l.
  Proof.
    induction K in x, l |- *; simpl; intros Ho Hn; try done.
    - destruct u; [done|]. rewrite papp_sepr /=. by apply IHK.
    - by apply IHK.
  Qed.

  Lemma pctx_no_sum_retype {𝔅 𝔄} (K: pctx 𝔅 𝔄) 𝔅' : pctx_no_sum K → pctx_no_sum (pctx_retype K 𝔅').
  Proof. induction K; simpl; try destr_tail; try destruct u; tauto. Qed.

  (** The tree of a leaf of a type whose values are MiniRust values (tagged by the metadata of
      a trait object) has plain bytes. *)
  Lemma ltype_obown_ofty_plain {iv: bool} {o} b {𝔄} (ty: type 𝔄) m x tπ d g tid l :
    (∀ x, ∃ w, ty.(ty_fval) x = Some (fv_tag (syn_pmeta x) (fv_lift w))) →
    ltype_obown o false b iv (OfTy ty) m PatLeaf (inl (PlaceIn x)) tπ d g tid l ⊢
    ∃ bs, ⌜(∀ π, bt_bytes (tπ π) = inr <$> bs) ∧
      length bs = (if b then ty_vsize ty x else ty_bsize ty)⌝.
  Proof.
    intros Hv. cbn [ltype_obowncb bleaf]. iIntros "(%bπ & %Htπ & H)". destruct b; cbn [rleaf_bown leaf_bownb].
    - iDestruct "H" as (x' fbs) "(-> & _ & %Hb & [_ (%R & %fv & _ & %HB & _)] & _)".
      destruct HB as ((Hlen & fv' & Hfv & Hr) & _ & _). destruct (Hv x) as [w Hw].
      rewrite Hw in Hfv. injection Hfv as <-. rewrite fv_top_tag_lift in Hr. apply frepr_lift in Hr as (bs & -> & _).
      iExists bs. iPureIntro. split; [intros π; by rewrite Htπ /= Hb|by rewrite length_fmap in Hlen].
    - iDestruct "H" as (x' fbs) "(-> & %Hb & [_ (%R & %fv & _ & %HB & _)] & _)".
      destruct HB as ((Hlen & fv' & Hfv & Hr) & _ & _). destruct (Hv x) as [w Hw].
      rewrite Hw in Hfv. injection Hfv as <-.
      have {}Hr : ∃ mm, frepr R mm fbs (fv_lift w).
      { revert Hr. destruct (syn_pmeta x); [eauto|eauto|]. by intros ?%frepr_nodyn. }
      destruct Hr as [? Hr]. apply frepr_lift in Hr as (bs & -> & _).
      iExists bs. iPureIntro. split; [intros π; by rewrite Htπ /= Hb|by rewrite length_fmap in Hlen].
  Qed.

End pctx_retype.
