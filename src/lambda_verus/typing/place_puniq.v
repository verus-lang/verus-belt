(** * Owned places below unique borrows

  The operations on places rooted at an owned location ([p ◁ₗown{n} …], [place_own.v]) at
  a hole below any number of unique borrows ([PUniq] steps of the context, interleaved
  with fields, owned pointers and sums), through the access of [pctx_acc.v]: the enclosing
  borrows are opened (with the credits of a program step, bounded by the depth of the
  place) and closed again with the new hole, extending their reservations by the new
  prophecy variables of the hole. The hole is in [Owned] mode ([pctx_uend K = None]) or, if
  it is the whole referent of the innermost borrow ([pctx_uend K = Some κ], e.g. [**x] for
  [x: &mut &mut i32]), in [Uniq κ] mode.

  - [type_change_vplace_instr]: change the place type at the hole by a conversion
    ([vplace_uconv]) at the mode of the hole. Instances: unfolding and folding a unique
    borrow ([OfTy (&uniq{κ'} ty)] ↔ [UniqLty (OfTy ty) κ']) and a pair (both modes), and an
    owned pointer ([Owned] mode).
  - [type_borrow_place_instr] (the mutable borrow, instruction [&ᵘ e]; by the mode
    of the hole, [borrow_wp_owned] and [borrow_wp_uniq]): mutable borrow of
    the hole at a given lifetime [α] included in all enclosing borrow lifetimes;
    [unblock_tctx_oplace_deep], [unblock_tctx_vplace_uniq]: unblocking.
  - (Reads and writes are [type_read_place_instr] of [place_read.v] and
    [type_write_place_instr] of [place_write.v].)
  - (Dropping an owned place with nested unique borrows whose leaves are blocked,
    [lty_rslv] and [type_drop_oplace_deep_instr], is in [place_resolve.v]; resolving to a
    readable state is [type_resolve_place_instr] of [place_res_rslv.v].)
  - [unblock_tctx_vplace_shr_deep]: unblocking a shared-blocked hole (the shared borrow is
    [type_share_place_instr] of [place_fat.v]).

  See [design_docs/verus-belt-phase3-design.md], section "PUniq", and the examples [examples/get_first.v] and [examples/place_deep.v]. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own place_ghost.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit freeable_util place_shr place_resolve pctx_tree pctx_retype bmask_plug.
From lrust.util Require Import proph_bor.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section puniq.
  Context `{!typeG Σ}.

  Lemma lctx_lft_alive_static_r E L κ : lctx_lft_alive E L κ → lctx_lft_alive E L (κ ⊓ static).
  Proof. intros. apply lctx_lft_alive_intersect; [done|apply lctx_lft_alive_static]. Qed.

  Lemma pctx_uend_ulfts {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_uend K = Some κ → κ ∈ pctx_ulfts K.
  Proof.
    induction K; simpl; try done.
    destruct K; [intros [= ->]; set_solver|..]; intros; apply elem_of_cons; right; by apply IHK.
  Qed.

  Lemma typed_instr_tr_impl {𝔄l 𝔅l} E L I (T: tctx 𝔄l) e (T': val → tctx 𝔅l) tr tr' :
    (∀ post xl mask π, tr' post xl mask π → tr post xl mask π) →
    typed_instr E L I T e T' tr → typed_instr E L I T e T' tr'.
  Proof.
    iIntros (Himp Hty tid post mask iκs xl) "LFT LCNT TIME PROPH UNIQ E L I T Obs".
    iApply (Hty with "LFT LCNT TIME PROPH UNIQ E L I T"). iApply (proph_obs_impl with "Obs").
    intros π. apply Himp.
  Qed.

  Lemma unblock_tctx_impl {𝔄l 𝔄l'} E L κ (T: tctx 𝔄l) (T': tctx 𝔄l') f f' :
    (∀ π xl xl', f π xl xl' → f' π xl xl') → unblock_tctx E L κ T T' f → unblock_tctx E L κ T T' f'.
  Proof.
    iIntros (Himp Un G tid xl ?) "LFT LCNT TIME PROPH UNIQ E L G †κ T".
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E L G †κ T") as (d xl') "[⧖ Upd]".
    iModIntro. iExists d, xl'. iFrame "⧖".
    iApply (step_fupd_wand with "Upd"). iIntros "Upd".
    iApply (step_fupdN_wand with "Upd"). iIntros ">($ & $ & Obs)". iModIntro.
    iApply (proph_obs_impl with "Obs"). intros π. apply Himp.
  Qed.

  Lemma big_sepL_pat_ok_nil (κs: list lft) p :
    pat_blk_lfts p = [] → ⊢ [∗ list] κ ∈ κs, pat_ok κ p.
  Proof. iIntros (Hp). iApply big_sepL_intro. iIntros "!>" (???). by rewrite /pat_ok Hp. Qed.

  (** The blocked lifetimes of a new place type [lt'] at the hole of [K], replacing [lt]:
      each was blocked in [lt] (and, if an opened node of [lt'] keeps it alive, one of [lt]
      does too), or is included in the enclosing borrow lifetimes ([pctx_blft K]). *)
  Definition lty_blk_ok (E: elctx) (L: llctx) {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) : Prop :=
    Forall (λ α, (α ∈ pat_blk_lfts (lty_pat lt) ∧
                   (α ∈ pat_okeys (lty_pat lt') → α ∈ pat_okeys (lty_pat lt))) ∨
                 lctx_lft_incl E L α (pctx_blft K))
      (pat_blk_lfts (lty_pat lt')).

  Lemma lty_blk_ok_nil E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    pat_blk_lfts (lty_pat lt') = [] → lty_blk_ok E L K lt lt'.
  Proof. rewrite /lty_blk_ok=> ->. constructor. Qed.
  Local Hint Extern 0 (lty_blk_ok _ _ _ _ _) => apply lty_blk_ok_nil; done : core.

  Lemma lty_blk_ok_same E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) →
    pat_okeys (lty_pat lt') ⊆ pat_okeys (lty_pat lt) → lty_blk_ok E L K lt lt'.
  Proof. intros Hb Ho. apply Forall_forall=> α Hα. left. split; [by apply Hb|by apply Ho]. Qed.

  Lemma lty_blk_ok_incl E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    Forall (λ α, lctx_lft_incl E L α (pctx_blft K)) (pat_blk_lfts (lty_pat lt')) →
    lty_blk_ok E L K lt lt'.
  Proof. intros H. eapply Forall_impl; [done|]. by right. Qed.

  (** A change of the hole of a frame [Ks] (below no shared reference) to a place type with no
      blocked lifetimes keeps the blocked lifetimes of the frame. *)
  Lemma lty_blk_ok_plug_nil E L {𝔅 ℭ 𝔄} (K: pctx ℭ 𝔄) (Ks: pctx 𝔅 ℭ) (X X': lty 𝔅) :
    pctx_no_shr Ks → pat_blk_lfts (lty_pat X') = [] →
    lty_blk_ok E L K (pctx_plug Ks X) (pctx_plug Ks X').
  Proof.
    intros HKs Hp. apply lty_blk_ok_same; rewrite !lty_pat_plug.
    - apply pat_blk_lfts_plug_mono. rewrite Hp. apply list_subseteq_nil.
    - intros α. rewrite (pat_okeys_plug Ks (lty_pat X')) // (pat_okeys_plug Ks (lty_pat X)) //.
      rewrite !elem_of_app. intros [?|Ho]; [by left|].
      apply pat_okeys_blk_lfts in Ho. rewrite Hp in Ho. by apply not_elem_of_nil in Ho.
  Qed.

  Lemma pat_mix_of_blk_ok E L {𝔅 𝔄} (K: pctx 𝔅 𝔄) lt lt' :
    pctx_no_shr K → lty_blk_ok E L K lt lt' →
    llctx_interp L -∗ elctx_interp E -∗ pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt').
  Proof.
    iIntros (HK Hb) "L #E". rewrite /pat_mix.
    iAssert (∀ α, ⌜α ∈ pat_blk_lfts (lty_pat lt')⌝ →
      ⌜α ∈ pat_blk_lfts (lty_pat lt) ∧ (α ∈ pat_okeys (lty_pat lt') → α ∈ pat_okeys (lty_pat lt))⌝ ∨
      α ⊑ pctx_blft K)%I as "#Hb".
    { iIntros (α Hα). rewrite /lty_blk_ok Forall_forall in Hb.
      destruct (Hb α Hα) as [?|Hi]; [by iLeft|]. iRight.
      iDestruct (Hi with "L") as "#Hi". by iApply "Hi". }
    iApply big_sepL_intro. iIntros "!>" (i α Hi). apply elem_of_list_lookup_2 in Hi.
    iDestruct ("Hb" $! α Hi) as "[$|#Hα]". iRight.
    iApply big_sepL_intro. iIntros "!>" (j κ Hj). iApply (llftl_incl_trans with "Hα").
    iApply pctx_blft_incl; [done|by eapply elem_of_list_lookup_2].
  Qed.

  (** * Changing the place type at the hole *)

  (** The location of the hole is at a valid range of the size of its value, if the root
      location is. *)
  Lemma pctx_ptrs_hvalid {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_ptrs K n x l -∗
    ⌜ptr_valid_range l (syn_vbsize x) →
      ptr_valid_range (pctx_thin_ptr K n x l) (syn_vbsize (pctx_get K x))⌝.
  Proof.
    induction K in x, l |- *; simpl.
    - iIntros "_". iPureIntro. done.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      apply IH. by apply struct_field_vbound.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros _. by apply IH.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      have Hl' : ptr_valid_range (l +ₗ enum_offset EL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply enum_offset_bound. }
      apply IH. rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /psum_proj_or. exact Hl'.
    - iIntros "(_ & [%Hv _] & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros _. by apply IH.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros _. by apply IH.
    - iIntros "(_ & %Hv & _ & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro.
      intros _. by apply IH.
    - iIntros "(%Hk & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      try destruct Hk as [_ Hk].
      apply IH. eapply ptr_valid_range_le; [exact Hl|]. simpl.
      rewrite length_take_le //. by apply Nat.mul_le_mono_r.
    - iIntros "(%Hp & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      apply IH. eapply ptr_valid_range_shift; [exact Hl|]. simpl.
      destruct Hp as (_ & Hk). rewrite length_drop -Nat.mul_add_distr_r.
      apply Nat.mul_le_mono_r. apply (le_add_sub_le _ _ Hk).
    - iIntros "(%Hp & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      simpl in Hl. rewrite Hp Nat.mul_1_l in Hl. apply IH.
      by rewrite syn_vbsize_sized; [|eapply ptr_valid_range_sized].
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      apply IH. simpl. by rewrite length_array_to_list -syn_bsize_array.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      have Hl' : ptr_valid_range (l +ₗ union_offset UL 𝔄l i) (syn_bsize (𝔄l !!ₗ i)).
      { eapply ptr_valid_range_shift; [done|]. apply union_offset_bound. }
      apply IH. rewrite syn_vbsize_sized; [done|]. eapply ptr_valid_range_sized.
      rewrite /union_get. exact Hl'.
    - iIntros "Ptrs". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. done.
    - iIntros "(%Hk & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      apply IH. simpl in Hl |- *. by rewrite syn_bsize_array -Hk.
    - iIntros "([_ %Hk] & Ptrs)". iDestruct (IHK with "Ptrs") as %IH. iPureIntro. intros Hl.
      simpl in Hl. apply IH.
      match type of Hl with ptr_valid_range _ (_ * syn_bsize ?A)%nat =>
        match type of Hk with px_len ?p 0 < _ =>
          have Hv : ptr_valid_range (l +ₗ (px_len p 0 * syn_bsize A)%nat) (syn_bsize A)
            by (eapply ptr_valid_range_shift; [exact Hl|];
              rewrite -Nat.mul_succ_l; apply Nat.mul_le_mono_r; exact Hk) end end.
      rewrite syn_vbsize_sized; [exact Hv|]. exact (ptr_valid_range_sized _ _ Hv).
  Qed.

  (** The same from the pointer cells of an access to a place rooted at a value. *)
  Lemma pctx_vbptrs_hvalid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} n x bss :
    pctx_vbptrs K n x bss -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x))⌝.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HS. iIntros "P".
    iDestruct (pctx_vbptrs_vptrs with "P") as "P".
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done;
      simpl; iDestruct "P" as "(%Hv & _ & P)"; iDestruct (pctx_ptrs_hvalid with "P") as %H;
      iPureIntro; apply H; first [exact Hv|exact (proj1 Hv)].
  Qed.

  (** The referent of the last pointer step, a unique borrow whose referent is the hole, has the
      alignment and the vtables of the hole ([vptr_ok]). *)
  Lemma pctx_ptrs_uend_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x l :
    pctx_uend K = Some κ →
    pctx_ptrs K n x l -∗ vptr_ok (pctx_thin_ptr K n x l) (pctx_get K x).
  Proof.
    induction K in x, l |- *; simpl; try done; intros Hu;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK);
      try (iIntros "(_ & _ & Ptrs)"; by iApply IHK); try (iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK).
    destruct K; simpl in *; [by iIntros "(_ & _ & $ & _)"|..];
      iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK.
  Qed.

  Lemma pctx_vbptrs_uend_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x bss :
    pctx_uend K = Some κ →
    pctx_vbptrs K n x bss -∗ vptr_ok (pctx_vloc K n x) (pctx_get K x).
  Proof.
    rename select (PctxVRoot K) into HR. iIntros (Hu) "P".
    iDestruct (pctx_vbptrs_vptrs with "P") as "P". revert Hu.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done; simpl;
      intros Hu; try (destruct K; [by iDestruct "P" as "(_ & $ & _)"|..]);
      iDestruct "P" as "(_ & _ & P)"; by iApply (pctx_ptrs_uend_vptr with "P").
  Qed.

  (** [vplace_uconv K κx lt lt' f]: a conversion of the hole of [K] from
      [lt] to [lt'] at its mode, at the [ltype_own] level (in the place of root value [x]),
      with a relation [f] between the old and the new value of the hole. It gets a token for
      [pctx_ulft K lt] (the enclosing borrows; at the whole referent of a unique borrow also
      the folded type of the hole, [pctx_ulft_uend_fold]) and for [κx], later credits
      and cumulative time receipts; it may depend on new prophecy variables [ζl'], whose
      tokens it hands out (to extend the reservations of the enclosing borrows) and gets
      back. The location [lh] of the hole is at a valid range of the size of its value
      ([pctx_vbptrs_hvalid]). Used for holes in [Uniq] mode, where it is a conversion at byte
      trees ([vplace_conv_of_uniq]). *)
  (** The same at a sized hole ([vplace_uconv_sized]). *)
  Definition vplace_usconv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    ∀ (x: ~~𝔄) ζm dh gh D tid lh (G: iProp Σ) E, Timeless G → lazyE ∪ ↑timeN ⊆ E →
      pctx_dlev K ≤ D → dh < D → ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      ltype_own_cp false (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp), ⌜f (pctx_get K x) y'⌝ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          ltype_own_cp false (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) dh gh tid lh ∗ G).

  Definition vplace_uconv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    ∀ (x: ~~𝔄) ζm dh gh D tid lh (G: iProp Σ) E, Timeless G → lazyE ∪ ↑timeN ⊆ E →
      pctx_dlev K ≤ D → dh < D → ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      ltype_own_gcp false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp), ⌜f (pctx_get K x) y'⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' y' ζm (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          ltype_own_gcp false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) dh gh tid lh ∗ G).

  Lemma vplace_uconv_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) κx lt lt' f :
    vplace_usconv K κx lt lt' f → vplace_uconv K κx lt lt' f.
  Proof.
    iIntros (Hc x ζm dh gh D tid lh G E ?????) "LFT PROPH UNIQ TIME Gk G ⧖ £ ⧗ H".
    rewrite ltype_own_gcp_sized.
    iMod (Hc with "LFT PROPH UNIQ TIME Gk G ⧖ £ ⧗ H") as (y' ζl' q ??) "[toks VS]"; [done..|].
    iModIntro. iExists y', ζl', q. iSplit; [done|].
    iSplitR; [iApply prfn_sem_sized; apply sized|]. iSplit; [done|]. iFrame "toks".
    iIntros "toks". iMod ("VS" with "toks") as "[H $]". by rewrite ltype_own_gcp_sized.
  Qed.

  (** ** Conversions of the hole at byte trees

      [vplace_conv_pre K κx lt lt' P f]: a conversion of the hole of [K] from [lt] to [lt'] at its
      mode, for values of the hole that satisfy the precondition [P] (a precondition of the
      rule's spec), with a relation [f] between the old and the new value of the hole; as
      [vplace_uconv], with the hole at its byte tree [tπh] in [Owned] mode ([hole_bown]), at
      any well-formed backend [bkh] ([[]] at a fat position); the new tree [tπh'] keeps the
      recorded bytes ([hole_ok K … None]: [hole_cond None] and [hole_ucond K None] in [Owned]
      mode, nothing in [Uniq] mode), and the new place type keeps the exclusive bytes of the
      hole if the frame sees them, at the values related by [P] and [f] ([hole_xok]). *)
  Definition vplace_conv_pre {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (P: ~~𝔅 → Prop)
      (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    hole_xok K lt lt' (λ y y', P y ∧ f y y') ∧
    ∀ (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, P (pctx_get K x) → Timeless G →
      lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp) tπh', ⌜f (pctx_get K x) y'⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' y' ζm (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' y' ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) tπh' dh gh tid lh ∗ G).

  Definition vplace_conv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    vplace_conv_pre K κx lt lt' (λ _, True) f.

  (** [vplace_conv_bmix K κx lt lt' P f]: as [vplace_conv_pre], given that each blocked
      lifetime of [lt'] is one of [lt] or is included in all the enclosing borrow lifetimes
      ([pat_bmix]). *)
  Definition vplace_conv_bmix {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (P: ~~𝔅 → Prop)
      (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    hole_xok K lt lt' (λ y y', P y ∧ f y y') ∧
    ∀ (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, P (pctx_get K x) → Timeless G →
      lazyE ∪ ↑timeN ⊆ E → pctx_dlev K ≤ D → dh < D → (pctx_vfat K → bkh = []) →
      ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ pat_bmix (pctx_ulfts K) (lty_pat lt) (lty_pat lt') -∗
      llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp) tπh', ⌜f (pctx_get K x) y'⌝ ∗
        ⟨π, sem_pmeta (prfn_den (lty_rfn lt' y' ζm (pctx_vpath K)) π) =
          sem_pmeta (prfn_den (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) π)⟩ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' y' ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) tπh' dh gh tid lh ∗ G).

  Lemma vplace_conv_bmix_of_pre {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx lt lt' P f :
    vplace_conv_pre K κx lt lt' P f → vplace_conv_bmix K κx lt lt' P f.
  Proof.
    intros [Hx Hc]. split; [done|]. iIntros (x ζm dh gh D tid lh tπh bkh G E ???????) "_".
    by iApply Hc.
  Qed.

  Lemma vplace_conv_pre_of_bmix {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx lt lt' P f :
    pat_blk_lfts (lty_pat lt') ⊆ pat_blk_lfts (lty_pat lt) →
    vplace_conv_bmix K κx lt lt' P f → vplace_conv_pre K κx lt lt' P f.
  Proof.
    intros Hs [Hx Hc]. split; [done|]. iIntros (x ζm dh gh D tid lh tπh bkh G E ???????).
    iApply Hc; [done..|]. by iApply pat_bmix_of_sub.
  Qed.

  (** The same at a sized hole (the flag of a fat position does not matter), without the
      condition on the exclusive bytes. *)
  Definition vplace_sconv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (κx: lft) (lt lt': lty 𝔅) (f: ~~𝔅 → ~~𝔅 → Prop) : Prop :=
    ∀ (x: ~~𝔄) ζm dh gh D tid lh tπh bkh (G: iProp Σ) E, Timeless G → lazyE ∪ ↑timeN ⊆ E →
      pctx_dlev K ≤ D → dh < D → ptr_valid_range lh (syn_vbsize (pctx_get K x)) →
    ⊢ llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ time_ctx -∗ bk_wf bkh -∗
      (G &&{↑NllftG}&&> @[pctx_ulft K lt ⊓ κx]) -∗ G -∗
      ⧖D -∗ £(D + 1) -∗ ⧗(D + 2) -∗
      hole_bown bkh false false (pctx_hinv K false) lt (pctx_kind K (Owned 0) x) (lty_pat lt)
        (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) tπh dh gh tid lh ={E}=∗
      ∃ y' ζl' (q: Qp) tπh', ⌜f (pctx_get K x) y'⌝ ∗
        ⌜∀ ζl, prfn_rsv (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K)) ζl →
          prfn_rsv (lty_rfn lt' y' ζm (pctx_vpath K)) (ζl ++ ζl')⌝ ∗
        ⌜hole_ok K (pctx_kind K (Owned 0) x) None (lty_rfn lt (pctx_get K x) ζm (pctx_vpath K))
          (lty_rfn lt' y' ζm (pctx_vpath K)) tπh tπh'⌝ ∗
        q:+[ζl'] ∗ (q:+[ζl'] ={E}=∗
          hole_bown bkh false false (pctx_hinv K false) lt' (pctx_kind K (Owned 0) x) (lty_pat lt')
            (lty_rfn lt' y' ζm (pctx_vpath K)) tπh' dh gh tid lh ∗ G).

  (** For a sized hole at a backend that is [[]] at a fat position, the flag of a fat
      position does not matter. *)
  Lemma hole_bown_unfat {iv: bool} {𝔅} `{!Sized 𝔅} bk o (v: bool) (lt: lty 𝔅) k p r tπh d g tid l :
    (v → bk = []) →
    hole_bown bk o v iv lt k p r tπh d g tid l ⊣⊢ hole_bown bk o false iv lt k p r tπh d g tid l.
  Proof. intros Hv. destruct k; simpl; [by apply ltype_obownb_unfat|apply ltype_own_gcp_sized]. Qed.

  Lemma vplace_conv_sized {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) κx lt lt' f :
    hole_xok K lt lt' f → vplace_sconv K κx lt lt' f → vplace_conv K κx lt lt' f.
  Proof.
    intros Hx Hc. split; [by eapply hole_xok_mono; [intros ?? []|]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E _ ???? Hv ?) "LFT PROPH UNIQ TIME Wf Gk G ⧖ £ ⧗ H".
    rewrite hole_bown_unfat //.
    iMod (Hc with "LFT PROPH UNIQ TIME Wf Gk G ⧖ £ ⧗ H") as (y' ζl' q tπh' ???) "[toks VS]"; [done..|].
    iModIntro. iExists y', ζl', q, tπh'. iSplit; [done|].
    iSplitR; [iApply prfn_sem_sized; apply sized|]. iSplit; [done|]. iSplit; [done|]. iFrame "toks".
    iIntros "toks". iMod ("VS" with "toks") as "[H $]". by rewrite hole_bown_unfat.
  Qed.

  (** The hole of a context in [Uniq] mode is not in a region below the root, and the frame
      does not see its exclusive bytes. *)
  Lemma pctx_uend_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ :
    pctx_uend K = Some κ → pctx_in_region K = false ∧ pctx_xseen K = false.
  Proof.
    induction K; simpl; intros Hu; try done; try (by apply IHK); try (split; [done|by apply IHK]).
    all: try (destruct (IHK Hu) as [-> ->]; done).
    all: split; [done|]; destruct K; try done; apply (IHK Hu).
  Qed.

  (** The old hole of a conversion is of the top-level variant of its value where the frame
      sees its exclusive bytes. *)
  Lemma hole_bown_topin {𝔅 𝔄} (K: pctx 𝔅 𝔄) bk o (v iv: bool) (lt: lty 𝔅) m x p y ζm q tπ d g tid l :
    hole_bown bk o v iv lt (pctx_kind K (Owned m) x) p (lty_rfn lt y ζm q) tπ d g tid l ⊢
      ⌜pctx_xseen K → lty_topin lt y⌝.
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - iIntros "_ !%". intros Hs. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hs.
    - rewrite pctx_kind_owned //. iIntros "H". iDestruct (ltype_obownb_topin with "H") as %?.
      by iIntros "!%".
  Qed.

  Lemma hole_xok_rxok_seen {𝔅 𝔄} (K: pctx 𝔅 𝔄) (lt lt': lty 𝔅) R y y' ζm q :
    hole_xok K lt lt' R → lty_wf (pctx_plug K lt) → R y y' → (pctx_xseen K → lty_topin lt y) →
    hole_rxok K lt (lty_rfn lt y ζm q) lt' (lty_rfn lt' y' ζm q).
  Proof. intros H Hw HR Ht Hs. apply H; [done|by apply (lty_wfs_plug K wpos_top)|done|auto]. Qed.

  (** Below a unique borrow ([Uniq] mode) the hole has no byte tree: a conversion in [Uniq]
      mode ([vplace_uconv]) is one at byte trees. *)
  Lemma vplace_conv_of_uniq {𝔅 𝔄} (K: pctx 𝔅 𝔄) κx lt lt' f :
    is_Some (pctx_uend K) → vplace_uconv K κx lt lt' f → vplace_conv K κx lt lt' f.
  Proof.
    intros [κ Hu] Hc. split; [intros Hx; by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E _ ??????) "LFT PROPH UNIQ TIME _ Gk G ⧖ £ ⧗ H".
    have Hk := pctx_kind_uniq K κ 0 x Hu.
    iMod (Hc x ζm dh gh D tid lh G E with "LFT PROPH UNIQ TIME Gk G ⧖ £ ⧗ [H]")
      as (y' ζl' q Hf) "(Hsm & %Hrsv & toks & VS)"; [done..| |].
    { rewrite Hk. iExact "H". }
    iModIntro. iExists y', ζl', q, tπh. iSplit; [done|]. iFrame "Hsm toks". iSplit; [done|].
    iSplit; [by rewrite Hk|]. iIntros "toks". iMod ("VS" with "toks") as "[H $]". rewrite Hk. iExact "H".
  Qed.

  (** A conversion that keeps the value, the refinement and the byte tree of a sized hole. *)
  Lemma vplace_conv_same {𝔅 𝔄} `{!Sized 𝔅} (K: pctx 𝔅 𝔄) κx (lt lt': lty 𝔅) :
    hole_xok K lt lt' (=) → (∀ y ζm q, lty_rfn lt' y ζm q = lty_rfn lt y ζm q) →
    (∀ bk iv k y ζm q tπ d g tid l,
      hole_bown bk false false iv lt k (lty_pat lt) (lty_rfn lt y ζm q) tπ d g tid l ⊢
      hole_bown bk false false iv lt' k (lty_pat lt') (lty_rfn lt y ζm q) tπ d g tid l) →
    vplace_conv K κx lt lt' (=).
  Proof.
    intros Hx Hr Hc. apply vplace_conv_sized; [done|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "_ _ _ _ _ _ G _ _ _ H".
    iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [iPureIntro; intros ζl; by rewrite app_nil_r Hr|].
    iSplit; [iPureIntro; rewrite Hr; apply hole_ok_same|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G". rewrite Hr. by iApply Hc.
  Qed.

  (** A conversion of the hole in place ([vplace_conv_bmix]), which may use the well-formedness
      of the new hole; [k] more packages pay for at most [k] more receipts of the place. *)
  Lemma vplace_ghost_change_bmix_gen {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      κx (lt lt': lty 𝔅) P f k :
    lctx_lft_alive E L (pctx_lft K ⊓ κx) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    lty_vnrc (pctx_plug K lt') ≤ lty_vnrc (pctx_plug K lt) + k →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    (lty_wf_at (pctx_pos K) lt' → vplace_conv_bmix K κx lt lt' P f) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] (k + 2)
      (λ post '-[x], λ mask π, P (pctx_get K x.1) ∧ ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto Hfm HconvW tid post mask [x₀ ζm] [] D v Hpv.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ P _ Obs".
    iDestruct "Obs" as "#Obs". iMod (proph_obs_sat with "PROPH Obs") as %[π0 [HP _]]; [solve_ndisj|].
    iDestruct (proph_obs_impl with "Obs") as "Obs2"; [intros π [_ Hπ]; exact Hπ|].
    iDestruct (vplace_at_plug with "P") as (Hwf) "(#⧖ & ⧗p & Own)".
    destruct (HconvW (Hto (lty_wf_plug K lt Hwf))) as [Hxok Hconv].
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hs : lty_hok K lt' by apply lty_hok_hole_of_wf, Hto, lty_wf_plug.
    have Hok : lty_pmok lt by apply (lty_pmok_of_wf K lt Hwf).
    have Hok' : lty_pmok lt' by apply (lty_pmok_of_wf_to K lt lt' Hwf Hto).
    iDestruct (pkg_split k 2 with "⧗") as "[⧗k ⧗]".
    iDestruct (cumulative_time_receipt_mono k with "⧗k") as "⧗k"; [nia|].
    iDestruct (pkg_split 1 1 with "⧗") as "[⧗1 ⧗]". rewrite Nat.mul_1_l.
    iMod (pkg_credits with "TIME ⧗1 ⧖") as "[£ _]"; [solve_ndisj|].
    iDestruct (Alv with "LCNT L E") as "#Alv".
    iAssert (pat_mix (pctx_ulfts K) (lty_pat lt) (lty_pat lt'))%I as "#Mix".
    { iApply (pat_mix_of_blk_ok with "L E"); [apply pctx_no_shr_holds|done]. }
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hα0 & #Halfback)"; [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Hα0"). iApply llftl_intersect_incl_l. }
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1)) with "£") as "[£a £c]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K lt with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & (%Hvf & _ & #Wf) & H & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|by apply lty_rfn_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iDestruct (guards_ulft_uincl with "UI Hα0") as "#Hα".
    iDestruct (cumulative_time_receipt_mono (D + 2) with "⧗") as "⧗"; [lia|].
    iDestruct (pctx_vbptrs_hvalid with "P") as %Hhv.
    iDestruct (hole_bown_topin with "H") as %Htop.
    iMod (Hconv x₀ ζm dh gh D tid _ tπh bkh (fractional.half γh) with "[] LFT PROPH UNIQ TIME Wf Hα H2 ⧖ £c ⧗ H")
      as (y' ζl' q tπh' Hfy) "(#Hsm & %Hrsv & %Hhok & toks & VS)"; [done|solve_ndisj|lia|lia|done|exact Hhv| |].
    { by iApply pat_bmix_of_mix. }
    iMod ("Cl" $! lt' (lty_rfn lt' y' ζm (pctx_vpath K)) dh gh D ζl' q
      (fractional.half γh) None tπh' with "[//] [//] [//] [//] [%] [%] [//] [%] [//] [%] Hsm [] ⧖ G' P toks VS")
      as "(Own & H1 & H2)".
    { rewrite !lty_rfn_pmeta //. by apply Hfm. }
    { apply lty_rok_rfn. }
    { lia. }
    { by eapply hole_xok_rxok_seen. }
    { by iRight. }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists (pctx_set K x₀ y', ζm), -[]. iFrame "L". iSplitL; last first.
    { iSplit; [done|]. iApply (proph_obs_impl with "Obs2")=> π Hπ. apply Hπ; [done..|]. by eexists. }
    iApply vplace_at_plug. iSplit; [iPureIntro; by apply (lty_wf_plug_to K lt lt' Hto Hf Hwf)|].
    iFrame "⧖". iSplitL "⧗p ⧗k".
    { iApply (cumulative_time_receipt_mono _ (lty_vnrc (pctx_plug K lt) + k) with "[⧗p ⧗k]");
        [exact Hnrc|]. iApply cumulative_time_receipt_sep. iFrame. }
    by rewrite pctx_get_set // pctx_vrfn_set.
  Qed.

  Lemma vplace_ghost_change_pre_gen {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      κx (lt lt': lty 𝔅) P f :
    lctx_lft_alive E L (pctx_lft K ⊓ κx) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt →
    (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    (lty_wf_at (pctx_pos K) lt' → vplace_conv_pre K κx lt lt' P f) →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[x], λ mask π, P (pctx_get K x.1) ∧ ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto Hfm Hconv.
    apply (vplace_ghost_change_bmix_gen _ _ _ K κx _ _ _ _ 0); try done.
    - rewrite Nat.add_0_r. by apply lty_vnrc_plug_le.
    - intros Hwf. by apply vplace_conv_bmix_of_pre, Hconv.
  Qed.

  Lemma vplace_ghost_change_pre {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      κx (lt lt': lty 𝔅) P f :
    lctx_lft_alive E L (pctx_lft K ⊓ κx) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    vplace_conv_pre K κx lt lt' P f →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[x], λ mask π, P (pctx_get K x.1) ∧ ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto Hfm Hconv.
    apply (vplace_ghost_change_pre_gen _ _ _ K κx); try done.
  Qed.

  Lemma vplace_ghost_change {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      κx (lt lt': lty 𝔅) f :
    lctx_lft_alive E L (pctx_lft K ⊓ κx) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    vplace_conv K κx lt lt' f →
    vplace_ghost E L p (pctx_plug K lt) +[] (pctx_plug K lt') +[] 2
      (λ post '-[x], λ mask π, ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof.
    intros Alv Hf Hsz Hnrc Hp Hh Hto Hfm Hconv.
    eapply vplace_ghost_tr; [|apply (vplace_ghost_change_pre _ _ _ K κx lt lt' (λ _, True) f)];
      [|done..|].
    - intros post [x []] mask π Hπ. by split.
    - destruct Hconv as [Hx Hc]. split; [done|]. iIntros (x ζm dh gh D tid lh tπh bkh G E' _). by apply Hc.
  Qed.

  Lemma type_change_vplace_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      κx (lt lt': lty 𝔅) f :
    lctx_lft_alive E L (pctx_lft K ⊓ κx) →
    lty_fold lt' = lty_fold lt → lty_size lt' = lty_size lt → (∀ e mm, lty_num_receipts lt' e mm ≤ lty_num_receipts lt e mm) →
    lty_blk_ok E L K lt lt' →
    pctx_hnsl K → lty_wf_to (pctx_pos K) lt lt' → (∀ y y', f y y' → syn_pmeta y' = syn_pmeta y) →
    vplace_conv K κx lt lt' f →
    typed_instr E L I +[p ◁ₗ pctx_plug K lt] (Seq Skip Skip)
      (const +[p ◁ₗ pctx_plug K lt'])
      (λ post '-[x], λ mask π, ∀ x', x'.2 = x.2 → pctx_in K x.1 →
        (∃ y', f (pctx_get K x.1) y' ∧ x'.1 = pctx_set K x.1 y') → post -[x'] mask π).
  Proof. intros. apply typed_instr_of_ghost2. by eapply vplace_ghost_change. Qed.

  (** ** Structs *)

  (** In [Owned] mode, the tree of the leaf and that of the struct of its fields have the same
      bytes ([struct_ofty_frz_bown], [struct_bown_ofty_frz]). *)
  Lemma vplace_conv_struct_unfold {𝔅l 𝔄} Lay (K: pctx (structₛ Lay 𝔅l) 𝔄) κx (tyl: typel 𝔅l) :
    vplace_conv K κx (OfTy (struct_ty Lay tyl)) (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) (=).
  Proof.
    apply vplace_conv_sized; [apply hole_xok_of_nil; intros ?; first [done|exact (lty_excl_struct_ofty _ _ tyl)]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "#LFT #PROPH #UNIQ _ _ #Gk G _ _ _ H".
    have Hrsv : ∀ ζl, prfn_rsv (lty_rfn (OfTy (struct_ty Lay tyl)) (pctx_get K x) ζm (pctx_vpath K)) ζl →
      prfn_rsv (lty_rfn (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) (pctx_get K x) ζm (pctx_vpath K)) (ζl ++ []).
    { intros ??. rewrite lty_rfn_struct_ofty. apply prfn_rsv_fields_in. }
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok].
      iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|]. iSplit; [done|].
      iSplit; [done|]. iSplitR; [done|]. iIntros "_". rewrite lty_rfn_struct_ofty.
      iApply (struct_ofty_unfold_uniq with "LFT PROPH UNIQ [] G H");
        [trans lazyE; [|set_solver]; rewrite /lazyE; solve_ndisj|].
      iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      by iApply pctx_ulft_uend.
    - rewrite (pctx_kind_owned K) //. cbn [hole_bown].
      iDestruct "H" as (bπ Ht y fbs -> Hb) "[B Gh]".
      iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [done|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht Hb| |apply hole_rpin_leaf].
        intros n' π. by rewrite lty_rfn_struct_ofty prfn_bmask_fields_in prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G". rewrite lty_rfn_struct_ofty.
      iApply struct_ofty_frz_bown. iFrame.
  Qed.

  Lemma vplace_conv_struct_fold {𝔅l 𝔄} Lay (K: pctx (structₛ Lay 𝔅l) 𝔄) κx (tyl: typel 𝔅l) :
    vplace_conv K κx (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) (OfTy (struct_ty Lay tyl)) (=).
  Proof.
    apply vplace_conv_sized; [apply hole_xok_of_nil; intros ?; first [done|exact (lty_excl_struct_ofty _ _ tyl)]|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE ???) "#LFT #PROPH #UNIQ _ _ #Gk G _ £ _ H".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    destruct (pctx_uend K) as [κ|] eqn:Hu.
    - rewrite (pctx_kind_uniq K κ) //. cbn [hole_bown hole_ok].
      iModIntro. iExists (pctx_get K x), [], 1%Qp, tπh. iSplit; [done|]. iSplit.
      { iPureIntro. intros ??. apply prfn_rsv_in. }
      iSplit; [done|]. iSplitR; [done|]. iIntros "_". rewrite lty_rfn_struct_ofty.
      have Hfo := pctx_ulft_uend_fold K κ (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl)) Hu.
      rewrite /= lty_fold_ofty_fields in Hfo.
      iApply (struct_ofty_fold_uniq with "LFT PROPH UNIQ [] [] G £ H");
        [trans lazyE; [|set_solver]; rewrite /lazyE; solve_ndisj| |].
      { iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
        by iApply pctx_ulft_uend. }
      iApply (guards_transitive with "Gk"). iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|].
      iApply Hfo.
    - rewrite (pctx_kind_owned K) //. cbn [hole_bown]. rewrite lty_rfn_struct_ofty.
      iDestruct (struct_bown_ofty_frz with "H") as (fbs Ht) "[B Gh]".
      iModIntro. iExists (pctx_get K x), [], 1%Qp, (λ _, bt_leaf fbs). iSplit; [done|].
      iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplit.
      { iPureIntro. apply hole_keep_ok, hole_keep_bytes; [intros π; by rewrite Ht| |apply hole_rpin_leaf].
        intros n' π. by rewrite prfn_bmask_fields_in prfn_bmask_inl. }
      iSplitR; [done|]. iIntros "_ !>". iFrame "G".
      iExists (λ _, fbs). iSplit; [done|]. iExists (pctx_get K x), fbs. by iFrame.
  Qed.

  Lemma ghost_unfold_vplace_struct {𝔅l 𝔄} `{!TCForall Sized 𝔅l} E L p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (OfTy (struct_ty Lay tyl))) +[] (pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=)); [by apply lctx_lft_alive_static_r|by rewrite /= lty_fold_ofty_fields|
        done|by rewrite lty_num_receipts_struct_ofty|apply lty_blk_ok_nil, pat_blk_lfts_ofty_fields|
        by apply pctx_hnsl_nslice|
        apply lty_wf_to_all=> s; apply lty_wfg_unfold_struct; [by apply TCForall_Forall|apply lty_ileafb_hmap_ofty]|
        by intros ?? ->|apply vplace_conv_struct_unfold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_unfold_oplace_struct_instr {𝔅l 𝔄} `{!TCForall Sized 𝔅l} E L I p n Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (struct_ty Lay tyl))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_unfold_vplace_struct _ _ _ _ (POwn n K)). Qed.

  Lemma ghost_fold_vplace_struct {𝔅l 𝔄} E L p Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoShr K} `{!PctxVRoot K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))) +[] (pctx_plug K (OfTy (struct_ty Lay tyl))) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (=));
        [by apply lctx_lft_alive_static_r|by rewrite /= lty_fold_ofty_fields|done|
         by rewrite lty_num_receipts_struct_ofty|done|by apply pctx_hnsl_nslice|
         apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
         by intros ?? ->|apply vplace_conv_struct_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_fold_oplace_struct_instr {𝔅l 𝔄} E L I p n Lay (K: pctx (structₛ Lay 𝔅l) 𝔄)
      `{!PctxNoShr K} (tyl: typel 𝔅l) :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (StructLty Lay (hmap (λ _ ty, OfTy ty) tyl))]
      (Seq Skip Skip) (const +[p ◁ₗown{n} pctx_plug K (OfTy (struct_ty Lay tyl))])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_fold_vplace_struct _ _ _ _ (POwn n K)). Qed.

  (** ** Unique borrows *)

  Lemma prfn_rsv_uniq_leaf {𝔄} l' (y: ~~𝔄) ξi ζl :
    prfn_rsv (inr (l', inl (PlaceIn y), ξi) : prfn (uniq_borₛ 𝔄)) (ζl ++ [uniq_prvar y ξi]).
  Proof.
    simpl. split; [apply prfn_rsv_in|]. rewrite prfn_wit_in.
    apply (proph_dep_weaken _ [uniq_prvar y ξi]); [set_solver|].
    apply (proph_dep_constr fst (λ π, π (uniq_prvar y ξi))), proph_dep_one.
  Qed.

  (** Unfolding a unique borrow at a hole in [Owned] mode: the token of the prophecy
      variable of the borrow is taken from its body, to extend the reservations of the
      enclosing borrows. *)
  (** The frozen bytes of a unique borrow at a backend [bk]: the cell of its pointer. *)
  Lemma bkfrz_uniq_bor_gen {𝔄} bk (ty: type (uniq_borₛ 𝔄)) l' x ξi d g idx l fbs :
    bkfrz bk ty l (l', x, ξi, d, g, idx) fbs ⊣⊢
      ∃ bs, ⌜fbs = inr <$> bs⌝ ∗ ptr_vcell_atb bk l l' (syn_pmeta x) bs.
  Proof.
    rewrite bkfrz_g. iSplit.
    - iIntros "[B G]". iDestruct (bytes_frz_g_fval with "G") as %[fv Hfv].
      rewrite ty_fval_nocell in Hfv; [|done]. apply fmap_Some in Hfv as (v & Hv & _).
      rewrite (bytes_frz_g_plain _ _ _ v) //. iDestruct "G" as %(Hfbs & Hb & Hal).
      rewrite ty_bytes_syn syn_bytes_uniq_bor_gen in Hb. rewrite ty_align_uniq_bor in Hal.
      iExists _. iSplit; [done|]. rewrite ptr_vcell_atb_eq bkmt_b /bkbytes -Hfbs. by iFrame.
    - iIntros "(%bs & -> & C)". rewrite ptr_vcell_atb_eq bkmt_b /bkbytes.
      iDestruct "C" as "(B & %Hpv & %Hal)". iFrame "B". by iApply bytes_frz_g_uniq_bor_gen.
  Qed.

  (** Unfolding the leaf of a unique borrow at byte trees, at a backend [bk]: the tree of the
      node of the borrow is that of its pointer. *)
  Lemma uniq_ofty_unfold_bown {iv: bool} bk m {𝔄} (ty: type 𝔄) κ l' x ξi d' g' idx tπ d g tid l :
    ty_vvalid ty l' x →
    time_ctx -∗ vptr_ok l' x -∗ ⧗(2 + m) -∗
    ltype_obownb bk false false false iv (OfTy (&uniq{κ} ty)) m (lty_pat (OfTy (&uniq{κ} ty)))
      (inl (PlaceIn (𝔄:=uniq_borₛ 𝔄) (l', x, ξi, d', g', idx))) tπ d g tid l -∗
    ltype_obownb bk false false false iv (UniqLty (OfTy ty) κ) m (lty_pat (UniqLty (OfTy ty) κ))
      (inr (l', inl (PlaceIn x), ξi)) tπ d g tid l.
  Proof.
    iIntros (Hvr) "#TIME #Vp ⧗ (%bπ & %Ht & %v & %fbs & -> & %Hb & B & Gho)".
    rewrite /ofty_owned_atb bkfrz_uniq_bor_gen. iDestruct "B" as (bs ->) "Pt".
    rewrite /= /uniq_bnodeb /uown_t /= prfn_pmeta_inl /= prfn_wit_in.
    iExists (λ _, bt_leaf []).
    iSplitL "Pt"; [iExists bs; iFrame "Pt"; iPureIntro; intros π; by rewrite Ht Hb|].
    iFrame "⧗ TIME Vp". iSplit; [done|]. iSplitR; [by rewrite oincl_leaf utok_leaf left_id|]. iNext.
    iDestruct "Gho" as "(#Incl & _ & _ & %Hle & Body)".
    iSplitR; [done|].
    iExists d', g'. iSplit; [done|]. iSplitL; [|done]. iExists x, idx. iSplit; [done|].
    iSplit; [iPureIntro; split; [done|by eapply ty_vvalid_pm_valid]|]. done.
  Qed.

  Lemma vplace_conv_uniq_unfold_own {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' :
    pctx_uend K = None →
    vplace_conv K κ' (OfTy (&uniq{κ'} ty)) (UniqLty (OfTy ty) κ') (=).
  Proof.
    intros Hu. apply vplace_conv_sized; [done|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE HdK ??) "#LFT #PROPH #UNIQ #TIME _ #Gk G ⧖ £ ⧗ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. have Hm := pctx_hmode_le K 0.
    set mh := pctx_hmode K 0.
    destruct (pctx_get K x) as [[[[[l' y] ξi'] d1] g1] idx'] eqn:Hy.
    iDestruct "H" as (bπ Ht v fbs -> Hb) "[Pt Gho]".
    iDestruct (lc_weaken mh with "£") as "£"; [lia|].
    iMod (lc_fupd_elim_laterN with "£ Gho") as "(#Incl' & %Hvr1 & #Vp1 & %Hle1 & Body1)".
    iDestruct "Body1" as (κp' γ') "(#Inclp' & (Gh1 & Tok1) & ⧗1 & #Bor1)".
    iAssert (G &&{↑NllftG}&&> @[κ'])%I as "#Gκ'".
    { iApply (guards_transitive with "Gk"). iApply llftl_intersect_incl_r. }
    iMod (proph_idx_bor_gen_tok_acc with "LFT Gκ' Tok1 Bor1 G") as "[ξ'tok ξ'back]";
      [trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]|].
    iModIntro. iExists (l', y, ξi', d1, g1, idx'), [uniq_prvar y ξi'], 1%Qp, tπh.
    iSplit; [done|]. iSplit; [iPureIntro; intros ??; apply prfn_rsv_uniq_leaf|].
    iSplit; [iPureIntro; apply hole_keep_ok, hole_keep_bytes; [done|intros n' π; by cbn|by apply hole_rpin_same_marks]|].
    rewrite big_sepL_singleton. iFrame "ξ'tok". iIntros "ξ'tok".
    iMod ("ξ'back" with "ξ'tok") as "[Tok1 $]". iModIntro.
    iDestruct (cumulative_time_receipt_mono (2 + mh) with "⧗") as "⧗"; [lia|].
    iApply (uniq_ofty_unfold_bown bkh mh ty κ' l' y ξi' d1 g1 idx' tπh dh gh tid lh Hvr1 with "TIME Vp1 ⧗").
    iExists bπ. iSplit; [done|]. iExists _, fbs. iSplit; [done|]. iSplit; [done|]. rewrite Hy. iFrame "Pt".
    iApply bi.laterN_intro. iFrame "Incl' Vp1". iSplit; [done|]. iSplit; [done|].
    iExists κp', γ'. rewrite /uniq_bodyγ /uniq_tokγ. by iFrame "∗#".
  Qed.

  (** Unfolding a unique borrow at a hole in [Uniq κ] mode (the referent of the innermost
      enclosing borrow is the unique borrow): the enclosing borrow is switched to the node
      of [UniqLty], and reserved for the prophecy variable of the unfolded borrow. *)
  Lemma vplace_conv_uniq_unfold_uniq {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ κ' :
    pctx_uend K = Some κ →
    vplace_uconv K κ' (OfTy (&uniq{κ'} ty)) (UniqLty (OfTy ty) κ') (=).
  Proof.
    intros Hu. apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE HdK ??) "#LFT #PROPH #UNIQ #TIME #Gk G ⧖ £ ⧗ H".
    rewrite (pctx_kind_uniq K κ) //. set ξi := pctx_hξi K x.
    have HE': ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    have HEG: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    destruct (pctx_get K x) as [[[[[l' y] ξi'] d1] g1] idx'] eqn:Hy.
    set v : ~~ (uniq_borₛ 𝔅) := (l', y, ξi', d1, g1, idx').
    iDestruct "H" as (x0 idx0 -> _) "(%κp & %γ & #Inclp & (Gh & Tok) & ⧗o & #Bor)".
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Ghh"). iApply (guards_transitive with "Gk").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply pctx_ulft_uend. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (uniq_ty κ' ty)])%I as "#Hty".
    { iApply (guards_transitive with "Ghh"). iApply (guards_transitive with "Gk").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply (pctx_ulft_uend_fold K κ). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ'])%I as "#Hκ'".
    { iApply (guards_transitive with "Hty"). iApply llftl_intersect_incl_l. }
    iMod (ghost_var_alloc (lstate_triv (𝔄:=unitₛ) ())) as (γf) "Tf".
    set node := ltype_obown true false false false (UniqLty (OfTy ty) κ') 0.
    iMod (proph_idx_bor_gen_acc_rebody_rsv E κ (uniq_prvar v ξi) (uniq_cell v dh gh γ) idx0
      (uniq_gbody κp (&uniq{κ'} ty) (syn_pmeta v) tid lh) (cpd_gbody κp γf (&uniq{κ'} ty) (syn_pmeta v) node tid lh)
      with "LFT PROPH UNIQ Hκ Tok Bor H1") as (wπ) "[Body Close]"; [done|].
    iMod (uniq_gbody_triv_open_at with "Gh Body") as "(%Hw & %fbs & %Hfb & Gh & Gh' & Pl)".
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iMod (lc_fupd_elim_later with "£ Pl") as "Pl".
    iMod (uniq_payload_at_run with "Hty H2 Pl") as "(H2 & #⧖' & Gho & Pt)"; [set_solver|].
    iAssert ⌜thin_ptr_aligned lh (ty_align (&uniq{κ'} ty))⌝%I as %Hal; [by iDestruct "Pt" as "[$ _]"|].
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iEval (rewrite vbytes_frz_sized /v bytes_frz_uniq_bor_gen) in "Pt".
    iDestruct "Pt" as (bs ->) "Pt".
    iDestruct "Gho" as "(#Incl' & %Hvr1 & #Vp1 & %Hle1 & Body1)".
    iDestruct "Body1" as (κp' γ') "(#Inclp' & (Gh1 & Tok1) & ⧗1 & #Bor1)".
    iMod (proph_idx_bor_gen_tok_acc with "LFT Hκ' Tok1 Bor1 H2") as "[ξ'tok ξ'back]";
      [solve_ndisj|].
    set r_o : prfn (uniq_borₛ 𝔅) := inr (l', inl (PlaceIn y), ξi').
    iModIntro. iExists v, [uniq_prvar y ξi'], 1%Qp.
    iSplit; [done|]. iSplit; [iPureIntro; intros ??; apply prfn_rsv_uniq_leaf|].
    rewrite big_sepL_singleton. iFrame "ξ'tok". iIntros "ξ'tok".
    iMod (ghost_var_update_halves (lstate_t (PatUniq PatLeaf) r_o (λ _, bt_leaf (inr <$> bs)))
      with "Gh Gh'") as "[Gh Gh']".
    iMod ("Close" $! (uniq_cell v dh gh γ) wπ [uniq_prvar y ξi'] 1%Qp (fractional.half γh)
      with "[] [] [ξ'tok] [Gh' Pt ⧗ ⧗1 Gh1 ξ'back]") as (idx'') "(Tok & #Bor' & H1 & H2)".
    { iApply pc_upd_refl. }
    { (* Back to the body of [&uniq], at the same state. *)
      iIntros "!>" (c2 w2) "Q". iModIntro. iNext.
      iDestruct "Q" as "[Q|[_ $]]". by iApply cpd_body_leaf. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ξ'tok". rewrite big_sepL_singleton.
      iMod ("ξ'back" with "ξ'tok") as "[Tok1 $]".
      iModIntro. iNext. iLeft. rewrite cpd_body_cell.
      have Hden: ∀ π, (wπ π).1 = prfn_den r_o π.
      { intros π. rewrite Hw /r_o /= !prfn_den_in /= prfn_wit_in.
        f_equal; try apply uniq_prvar_app_irrel. }
      iExists (PatUniq PatLeaf), r_o, (λ _, bt_leaf (inr <$> bs)). iFrame "Gh'".
      iSplit; [by rewrite /pat_ok|]. iSplit; [iPureIntro; intros π; by rewrite Hfb|].
      iSplit; [iPureIntro; exact Hden|].
      iSplit; [iPureIntro; eapply prfn_bok_const; [done|by intros]|].
      iApply (cpd_contents_eager (UniqLty (OfTy ty) κ') with "LFT PROPH UNIQ [] ⧖' [] [-]");
        [done|by left|by rewrite /pat_ok| |].
      { iApply proph_obs_true=> π. rewrite -Hden Hw. apply Hpb. }
      rewrite /= prfn_pmeta_inl prfn_wit_in /=. iExists (λ _, bt_leaf []).
      iSplitL "Pt". { iExists bs. by iFrame "Pt". }
      iFrame "TIME Incl' Vp1". iSplit; [done|].
      iSplitL "⧗". { iApply (cumulative_time_receipt_mono with "⧗"). lia. }
      iSplitR; [by rewrite oincl_leaf utok_leaf left_id|]. iExists d1, g1. iSplit; [done|]. rewrite /uown_t /=. iSplitL; [|done].
      iExists y, idx'. iSplit; [done|]. iSplit; [iPureIntro; split; [done|by eapply ty_vvalid_pm_valid]|].
      iExists κp', γ'. rewrite /uniq_bodyγ /uniq_tokγ. by iFrame "∗#". }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [done|].
    iDestruct (cpd_state_const with "Gh") as "Gh".
    iModIntro. iSplitL; [|by rewrite utok_nil]. rewrite /= /cpd_own. iExists v, κp, γ, γf, idx'', [uniq_prvar y ξi'].
    iFrame "∗#". iSplit; [iPureIntro; by apply (prfn_rsv_uniq_leaf _ _ _ [])|].
    iSplit; [iPureIntro; by split_and!|]. by iApply prfn_mobs_sized.
  Qed.

  Lemma vplace_conv_uniq_unfold {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) (ty: type 𝔅) κ' :
    vplace_conv K κ' (OfTy (&uniq{κ'} ty)) (UniqLty (OfTy ty) κ') (=).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu;
      [apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_uniq_unfold_uniq]|by apply vplace_conv_uniq_unfold_own].
  Qed.

  (** Folding back a unique borrow whose referent is a leaf, in [Owned] mode. The depths
      and the index of the value of the borrow change. *)
  (** Folding a unique borrow place into the leaf of its type at byte trees, at a backend
      [bk]: the leaf has the bytes of the node. *)
  Lemma uniq_ofty_fold_bown {iv: bool} bk m {𝔄} (ty: type 𝔄) κ l' x ξi tπ d g tid l :
    ltype_obownb bk false false false iv (UniqLty (OfTy ty) κ) m (lty_pat (UniqLty (OfTy ty) κ))
      (inr (l', inl (PlaceIn x), ξi)) tπ d g tid l ⊢
    ⧗(2 + m) ∗ ∃ d' g' idx,
      ltype_obownb bk false false false iv (OfTy (&uniq{κ} ty)) m (lty_pat (OfTy (&uniq{κ} ty)))
        (inl (PlaceIn (𝔄:=uniq_borₛ 𝔄) (l', x, ξi, d', g', idx)))
        (λ π, bt_leaf (bt_bytes (tπ π))) d g tid l.
  Proof.
    have ?: Inhabited (~~𝔄) := populate x. have ?: Inhabited Idx := populate idx_dummy.
    rewrite /= /uniq_bnodeb /uown_t /= prfn_pmeta_inl /= prfn_wit_in.
    iIntros "(%tπ' & (%bs & %Htπ & Pt) & %Hvr & Vp & $ & _ & _ & H)".
    iDestruct "H" as "(Incl & %d' & %g' & Hle & [(%y & %idx & Hy & _ & Body) _])".
    iExists d', g', idx, (λ π, bt_bytes (tπ π)). iSplit; [done|].
    iExists _, (inr <$> bs). iSplit; [done|]. iSplit; [iPureIntro; intros π; by rewrite Htπ|].
    rewrite /ofty_owned_atb bkfrz_uniq_bor_gen. iSplitL "Pt"; [iExists bs; by iFrame|].
    iNext. iDestruct "Hy" as %->. by iFrame.
  Qed.

  Lemma vplace_conv_uniq_fold_own {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) κx (ty: type 𝔅) κ' :
    pctx_uend K = None →
    vplace_conv K κx (UniqLty (OfTy ty) κ') (OfTy (&uniq{κ'} ty))
      (λ y y', ∃ d g idx, y' = uniq_bor_set_meta y d g idx).
  Proof.
    intros Hu. apply vplace_conv_sized; [done|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE HdK ??) "_ _ _ _ _ _ G _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown].
    destruct (pctx_get K x) as [[[[[l' y] ξi'] d1] g1] idx'] eqn:Hy.
    iDestruct (uniq_ofty_fold_bown with "H") as "[_ (%d' & %g' & %idx & H)]".
    iModIntro. iExists (l', y, ξi', d', g', idx), [], 1%Qp, (λ π, bt_leaf (bt_bytes (tπh π))).
    iSplit; [by iExists d', g', idx|]. iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplit; [iPureIntro; apply hole_keep_ok, hole_keep_bytes; [done|intros n' π; by cbn|apply hole_rpin_leaf]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame.
  Qed.

  (** Folding back in [Uniq κ] mode: the enclosing borrow is unreserved and switched back
      to the body of [&uniq] (as [tctx_vplace_fold_uniq] at the root). *)
  Lemma vplace_conv_uniq_fold_uniq {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) κx (ty: type 𝔅) κ κ' :
    pctx_uend K = Some κ →
    vplace_uconv K κx (UniqLty (OfTy ty) κ') (OfTy (&uniq{κ'} ty))
      (λ y y', ∃ d g idx, y' = uniq_bor_set_meta y d g idx).
  Proof.
    intros Hu. apply vplace_uconv_sized. iIntros (x ζm dh gh D tid lh G E ? HE HdK ??) "#LFT #PROPH #UNIQ #TIME #Gk G ⧖ £ ⧗ H".
    rewrite (pctx_kind_uniq K κ) //. set ξi := pctx_hξi K x.
    have HE': ↑Nllft ∪ ↑prophN ⊆ E. { trans lazyE; [rewrite /lazyE; solve_ndisj|set_solver]. }
    have HEG: ↑NllftG ⊆ E. { trans lazyE; [apply lazyE_NllftG|set_solver]. }
    destruct (pctx_get K x) as [[[[[l' y] ξi'] d1] g1] idx'] eqn:Hy.
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[H1 [H2 [#Ghh #Back]]]"; [done|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Ghh"). iApply (guards_transitive with "Gk").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply pctx_ulft_uend. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft (uniq_ty κ' ty)])%I as "#Hty".
    { iApply (guards_transitive with "Ghh"). iApply (guards_transitive with "Gk").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. by iApply (pctx_ulft_uend_fold K κ). }
    iDestruct "H" as "[H _]". iDestruct "H" as (x₀w κp γ γf idx0 ζl) "(#Inclp & _ & _ & _ & Tok & [%tπ0 [Gh _]] & Tf & ⧗o & #Bor)".
    iMod (cpd_rtok_unreserve with "LFT PROPH UNIQ Hκ H1 Tok Bor") as "[Tok H1]"; [done|].
    have ?: Inhabited (~~ (uniq_borₛ 𝔅)) := populate x₀w.
    iMod (proph_idx_bor_gen_acc_rebody_guarded E κ (uniq_prvar x₀w ξi) (uniq_cell x₀w dh gh γ)
      idx0 _ (uniq_gbody κp (&uniq{κ'} ty) (syn_pmeta x₀w) tid lh)
      with "LFT UNIQ Hκ Tok Bor H1") as (wπ) "[Body Close]"; [solve_ndisj|].
    iDestruct (bi.later_or with "Body") as "[Body|[>Tf' _]]"; last first.
    { iDestruct (cpd_tok_excl with "Tf Tf'") as "[]". }
    rewrite cpd_body_cell.
    iDestruct (lc_weaken 1 with "£") as "£"; [lia|].
    iMod (lc_fupd_elim_later with "£ Body") as (p1 r1 t1) "(_ & _ & _ & _ & Gh' & Upd)".
    iDestruct (ghost_var_agree with "Gh Gh'") as %(<- & <- & ->)%lstate_t_inj.
    iDestruct (cpd_contents_guarded with "Upd") as "Upd".
    iMod (guarded_upd_run with "Hty H2 Upd") as "(H2 & #⧖' & %t1' & _ & N)"; [set_solver|].
    iDestruct "N" as (tπ') "(Pt & %Hvr2 & #Vp2 & _ & _ & _ & #Incl' & %d2 & %g2 & %Hle2 & [C _])".
    iEval (rewrite prfn_wit_in /=) in "Vp2".
    iDestruct "C" as (y0 idx1 -> _) "Body1".
    set v' : ~~ (uniq_borₛ 𝔅) := (l', y, ξi', d2, g2, idx1).
    iDestruct "Pt" as (bs _) "Pt".
    iAssert (vbytes_frz (&uniq{κ'} ty) lh v' (inr <$> bs)) with "[Pt]" as "Pt".
    { rewrite vbytes_frz_sized /v' bytes_frz_uniq_bor_gen. iEval (rewrite prfn_pmeta_inl) in "Pt".
      iExists bs. by iFrame. }
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    iMod (ghost_var_update_halves (lstate_triv v') with "Gh Gh'") as "[Gh Gh']".
    iSpecialize ("Close" $! (uniq_cell v' dh gh γ) (uniq_cellπ v' (inr <$> bs) dh gh γ)).
    iMod (fupd_mask_mono with "(Close [] [Gh' Pt Body1] [Tf])") as (idx2) "(Tok & #Bor' & H1)";
      [solve_ndisj|by iApply uniq_pc_upd_cellπ| | |].
    { iApply (uniq_gbody_triv_close _ _ _ _ _ _ (inr <$> bs) with "Gh'"); [by intros|by intros|].
      iApply uniq_payload_at_intro_later. iNext. iFrame "⧖' Pt Incl' Body1 Vp2".
      iPureIntro. split; [by rewrite prfn_wit_in in Hvr2|lia]. }
    { iIntros "!>" (c2 w2) "P". iModIntro. iNext. iRight. iFrame. }
    iMod (fupd_mask_mono with "(Back H1 H2)") as "G"; [done|].
    iModIntro. iExists v', [], 1%Qp. iSplit; [by iExists d2, g2, idx1|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|]. iSplitR; [done|]. iIntros "_ !>".
    iFrame "G". rewrite /= /ofty_uniq. iExists v', idx2. iSplit; [done|]. iSplit; [done|].
    iApply (uniq_body_from_parts with "Inclp [Gh Tok] ⧗o [Bor']").
    - rewrite /uniq_tokγ (uniq_bor_tok_retarget _ x₀w). iFrame.
    - by rewrite /uniq_persγ (uniq_idx_bor_gen_retarget _ _ x₀w).
  Qed.

  Lemma vplace_conv_uniq_fold {𝔅 𝔄} (K: pctx (uniq_borₛ 𝔅) 𝔄) κx (ty: type 𝔅) κ' :
    vplace_conv K κx (UniqLty (OfTy ty) κ') (OfTy (&uniq{κ'} ty))
      (λ y y', ∃ d g idx, y' = uniq_bor_set_meta y d g idx).
  Proof.
    destruct (pctx_uend K) as [κ|] eqn:Hu;
      [apply vplace_conv_of_uniq; [by eexists|by eapply vplace_conv_uniq_fold_uniq]|by apply vplace_conv_uniq_fold_own].
  Qed.

  (** Unfolding the unique borrow at the hole of [K] (at any path, also below other unique
      borrows) into a nested place. *)
  Lemma ghost_unfold_vplace_uniq {𝔅 𝔄} E L p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K ⊓ κ') →
    vplace_ghost E L p (pctx_plug K (OfTy (&uniq{κ'} ty))) +[] (pctx_plug K (UniqLty (OfTy ty) κ')) +[] 2
      (λ post '-[x], post -[x]).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K κ' _ _ (=)); [done..|by apply pctx_hnsl_nslice|
        apply lty_wf_to_all=> s; by apply lty_wfg_unfold_uniq|by intros ?? ->|apply vplace_conv_uniq_unfold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & <- & Hx).
    simpl in *. subst. by rewrite pctx_set_get.
  Qed.

  Lemma type_unfold_oplace_uniq_instr {𝔅 𝔄} E L I p n (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoShr K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K ⊓ κ') →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (OfTy (&uniq{κ'} ty))] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (UniqLty (OfTy ty) κ')])
      (λ post '-[x], post -[x]).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_unfold_vplace_uniq _ _ _ (POwn n K)). Qed.

  (** Folding it back. *)
  Lemma ghost_fold_vplace_uniq {𝔅 𝔄} E L p (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K) →
    vplace_ghost E L p (pctx_plug K (UniqLty (OfTy ty) κ')) +[] (pctx_plug K (OfTy (&uniq{κ'} ty))) +[] 2
      (λ post '-[x], λ mask π, ∀ d g idx,
        post -[(pctx_set K x.1 (uniq_bor_set_meta (pctx_get K x.1) d g idx), x.2)]
          mask π).
  Proof.
    intros Alv. eapply vplace_ghost_tr;
      [|apply (vplace_ghost_change _ _ _ K static _ _ (λ y y', ∃ d g idx, y' = uniq_bor_set_meta y d g idx));
        [by apply lctx_lft_alive_static_r|done..|by apply pctx_hnsl_nslice|apply lty_wf_to_all=> s; apply lty_wfg_fold_ofty; [by intros []|done]|
         by intros ?? (? & ? & ? & ->)|apply vplace_conv_uniq_fold]].
    intros post [[x₀ ζm] []] mask π Hπ [x₀' ζm'] Hζ Hin (y' & (d & g & idx & ->) & Hx).
    simpl in *. subst. apply Hπ.
  Qed.

  Lemma type_fold_oplace_uniq_instr {𝔅 𝔄} E L I p n (K: pctx (uniq_borₛ 𝔅) 𝔄) `{!PctxNoShr K} (ty: type 𝔅) κ' :
    lctx_lft_alive E L (pctx_lft K) →
    typed_instr E L I +[p ◁ₗown{n} pctx_plug K (UniqLty (OfTy ty) κ')] (Seq Skip Skip)
      (const +[p ◁ₗown{n} pctx_plug K (OfTy (&uniq{κ'} ty))])
      (λ post '-[x], λ mask π, ∀ d g idx,
        post -[((x.1.1, pctx_set K x.1.2 (uniq_bor_set_meta (pctx_get K x.1.2) d g idx)), x.2)]
          mask π).
  Proof. intros. apply typed_instr_of_ghost2. by apply (ghost_fold_vplace_uniq _ _ _ (POwn n K)). Qed.

  (** ** Owned pointers (in [Owned] mode; the laters in front of the pointee are stripped
      with the credits of the step) *)

  (** The node of the box has the bytes of the leaf (those of its pointer cell); the pointee is
      at its frozen bytes. *)
  Lemma vplace_conv_own_unfold {𝔅 𝔄} (K: pctx (boxₛ 𝔅) 𝔄) κx n (ty: type 𝔅) :
    syn_sized 𝔅 ∨ syn_kind 𝔅 ≠ MKThin → pctx_uend K = None →
    vplace_conv K κx (OfTy (own_ty n ty)) (OwnPtrLty n (OfTy ty)) (=).
  Proof.
    intros Hsk Hu. apply vplace_conv_sized; [done|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE HdK ??) "_ _ _ _ _ _ G _ £ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown]. have Hm := pctx_hmode_le K 0.
    set mh := pctx_hmode K 0.
    destruct (pctx_get K x) as [[l' bs] y] eqn:Hy.
    iDestruct "H" as (bπ Ht v fbs -> Hb) "[Pt Gho]".
    iDestruct (lc_weaken mh with "£") as "£"; [lia|].
    iMod (lc_fupd_elim_laterN with "£ Gho") as "Gho".
    destruct dh as [|dh']; [done|].
    iDestruct "Gho" as "(Pt' & (Fr' & %Hvr' & #Vp) & Gho)".
    iAssert (▷ pm_vtable_own (syn_pmeta y))%I as "#Vtable". { iNext. by iApply ty_gho_own_pm_vtable. }
    iDestruct (oroot_own_ty_frz_inv with "Pt' Fr' [//] Vtable") as "(Pt' & %Hok & Fr')"; [exact Hsk|].
    rewrite bkfrz_box_gen. iDestruct "Pt" as (bp ->) "Pt".
    iModIntro. iExists ((l', bs), y), [], 1%Qp, tπh.
    iSplit; [done|]. iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplit; [iPureIntro; apply hole_keep_ok, hole_keep_bytes; [done|intros n' π; by cbn|by apply hole_rpin_same_marks]|].
    iSplitR; [done|]. iIntros "_ !>". iFrame "G".
    rewrite /= /own_bnodeb /ptr_bcellb /bleaf /rofty_rel_b /rofty_owned_at /prfn_pmeta !prfn_wit_in.
    iExists (λ _, bt_leaf bs). iSplitL "Pt"; [iExists bp; iFrame "Pt"; iPureIntro; intros π; by rewrite Ht Hb|].
    iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iSplitL "Fr'"; [by iApply bi.laterN_intro|].
    iSplit; [iPureIntro; intros π; by rewrite prfn_breg_in|].
    iSplit; [iPureIntro; intros π; rewrite bt_marks_leaf; apply bmark_ok_none|].
    iExists (λ _, bs). iSplit; [done|].
    iExists y, bs. iSplit; [done|]. iSplit; [done|]. iSplit; [done|].
    iFrame "Pt'". rewrite Nat.add_1_r /=. iNext. by iApply bi.laterN_intro.
  Qed.

  Lemma vplace_conv_own_fold {𝔅 𝔄} (K: pctx (boxₛ 𝔅) 𝔄) κx n (ty: type 𝔅) :
    pctx_uend K = None →
    vplace_conv K κx (OwnPtrLty n (OfTy ty)) (OfTy (own_ty n ty)) (=).
  Proof.
    intros Hu. apply vplace_conv_sized; [done|].
    iIntros (x ζm dh gh D tid lh tπh bkh G E ? HE HdK ??) "_ _ _ _ _ _ G _ _ _ H".
    rewrite (pctx_kind_owned K) //. cbn [hole_bown].
    destruct (pctx_get K x) as [[l' bs] y] eqn:Hy.
    iDestruct (ownptr_ofty_fold_bown_m _ n ty l' bs y with "H") as (fbs Hb) "H".
    iModIntro. iExists ((l', bs), y), [], 1%Qp, tπh. iSplit; [done|].
    iSplit; [iPureIntro; intros ??; apply prfn_rsv_in|].
    iSplit; [iPureIntro; apply hole_keep_ok, hole_keep_bytes; [done|intros n' π; by cbn|by apply hole_rpin_same_marks]|].
    iSplitR; [done|]. iIntros "_ !>". by iFrame "G".
  Qed.

  (** * Mutable borrow of a leaf below unique borrows *)

  Lemma pctx_hmode_ne {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} m e mm :
    pctx_hmode K m + pctx_ne K e mm =
      pctx_dlev K + e + (match pctx_ulfts K with [] => m | _ => mm end).
  Proof.
    rename select (PctxNoShr K) into HK. rewrite /PctxNoShr in HK.
    induction K in HK, m, e, mm |- *; simpl; simpl in HK; [lia|auto| |auto| |done|done|naive_solver..].
    - rewrite IHK //. destruct (pctx_ulfts K); lia.
    - rewrite IHK; [|done]. destruct (pctx_ulfts K); lia.
  Qed.

  (** The same for a context whose first step is the root pointer of a place rooted at a
      value. *)
  Lemma pctx_vhmode_ne_le {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} :
    pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HK.
    destruct K as [| |𝔅 𝔄' ? n K| |𝔅 𝔄' κ K| | | | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done.
    - have ?: PctxNoShr K by exact HK.
      pose proof (pctx_hmode_ne K 1 0 0). simpl in *. destruct (pctx_ulfts K); lia.
    - have ?: PctxNoShr K by exact HK.
      pose proof (pctx_hmode_ne K 0 1 0). simpl in *. destruct (pctx_ulfts K); lia.
  Qed.

  Lemma pctx_vhmode_ne_ge {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} :
    pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1.
  Proof.
    rename select (PctxVRoot K) into HR. rename select (PctxNoShr K) into HK.
    destruct K as [| |𝔅 𝔄' ? n K| |𝔅 𝔄' κ K| | | | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done.
    - have ?: PctxNoShr K by exact HK.
      pose proof (pctx_hmode_ne K 1 0 0). simpl in *. destruct (pctx_ulfts K); lia.
    - have ?: PctxNoShr K by exact HK.
      pose proof (pctx_hmode_ne K 0 1 0). simpl in *. destruct (pctx_ulfts K); lia.
  Qed.

  (** ** The mutable borrow as the evaluation of the pointer to the place *)

  (** A value of a type without cells at its depth [d]. *)
  Definition val_at {𝔄} (ty: type 𝔄) (x: ~~𝔄) (d: nat) (tid: thread_id) (v: val) : iProp Σ :=
    ∃ w, ⌜v = MLitV w ∧ ty.(ty_val) x = Some w⌝ ∗ ⧖d ∗ ty.(ty_gho_own) x d d tid.

  Lemma tctx_elt_val_at {𝔄} `{!NoCell 𝔄} tid p (ty: type 𝔄) x :
    tctx_elt_interp tid (p ◁ᵥ ty) x -∗ ∃ v d, ⌜eval_path p = Some v⌝ ∗ val_at ty x d tid v.
  Proof.
    iIntros "T". iDestruct (tctx_val_elim with "T") as (v Hp w d Hw) "[⧖ Gho]".
    iExists v, d. iSplit; [done|]. iExists w. by iFrame.
  Qed.

  Lemma val_at_tctx_elt {𝔄} tid (ty: type 𝔄) x d (v: val) :
    val_at ty x d tid v -∗ tctx_elt_interp tid (v ◁ᵥ ty) x.
  Proof.
    iIntros "(%w & [-> %Hw] & ⧖ & Gho)".
    iApply (tctx_val_intro with "⧖ Gho"); [by rewrite eval_path_of_val|done].
  Qed.

  (** [pctx_beval K p b e]: the program [e] evaluates to the pointer to the hole of [K] (for
      [b]) or to its address, from the value of the root [p] and the pointer cells of the path
      ([pctx_vptrs]), for a context whose splits at [EndLength] have the metadata of their
      slice ([pctx_mok K false], from the well-formedness of the place). *)
  Definition pctx_beval {𝔅 𝔄} (K: pctx 𝔅 𝔄) (p: path) (t b: bool) (e: expr) : Prop :=
    ∀ E n (G: iProp Σ) x bss, ↑naN ⊆ E → pctx_mok K false →
      eval_path p = Some (MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))) →
      G -∗ pctx_vbptrs K n x bss -∗
      WP e @ E {{ w, ⌜w = pe_tres t b (pctx_vloc K n x) (syn_pmeta (pctx_get K x))⌝ ∗ G ∗
        pctx_vbptrs K n x bss }}.

  (** [pctx_bevalP K p b e n P]: [pctx_beval] at the size [n] of the hole, for the values [x]
      of the place that satisfy [P] (e.g. a given pointer [e] that equals the pointer to the
      hole at the value of the place). *)
  Definition pctx_bevalP {𝔅 𝔄} (K: pctx 𝔅 𝔄) (p: path) (t b: bool) (e: expr) (n: nat)
      (P: ~~𝔄 → Prop) : Prop :=
    ∀ E (G: iProp Σ) x bss, P x → ↑naN ⊆ E → pctx_mok K false →
      eval_path p = Some (MLitV (ptr_value (pctx_vrloc K n x) (pctx_vrmeta K x))) →
      G -∗ pctx_vbptrs K n x bss -∗
      WP e @ E {{ w, ⌜w = pe_tres t b (pctx_vloc K n x) (syn_pmeta (pctx_get K x))⌝ ∗ G ∗
        pctx_vbptrs K n x bss }}.

  Lemma pctx_bevalP_of {𝔅 𝔄} (K: pctx 𝔅 𝔄) p t b e n P :
    pctx_beval K p t b e → pctx_bevalP K p t b e n P.
  Proof. intros Hev E G x bss _. apply Hev. Qed.

  (** The program of the place of the hole. *)
  Lemma pctx_beval_vb {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} p (t b: bool) :
    (b → pctx_ptail K false) → pctx_beval K p t b (pe_eval t b (pctx_place K (PEVal p))).
  Proof.
    iIntros (Hb E n G x bss HE Hmok Hp) "G P". iApply (wp_wand with "[G P]").
    { iApply (wp_pctx_vbb E K n G x bss p True%I t b HE Hb Hmok with "[G] P").
      iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
    iIntros (w) "($ & _ & $ & $)".
  Qed.

  (** [borrow_wp E L p K α ty t b e]: the mutable borrow of the leaf [OfTy ty] at the hole of [K]
      (in the place rooted at [p]) at [α], as the evaluation [e] of the pointer to the hole
      (for [b], [pctx_beval]) or of its address, the place at its depth [D] and at a value [x₀]
      that satisfies [P]. Two packages
      [⧗(S (S D))] pay for it in advance. The result is the new borrow [&uniq{α} ty], at [D], and
      the place with the leaf [UniqBlocked ty α], at [D]. *)
  Definition borrow_wp {𝔅 𝔄} (E: elctx) (L: llctx) (p: path) (K: pctx 𝔅 𝔄) (α: lft)
      (ty: type 𝔅) (t b: bool) (e: expr) (P: ~~𝔄 → Prop) : Prop :=
    ∀ tid x₀ ζm D v, P x₀ → eval_path p = Some v →
      llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
      llctx_interp L -∗ ⧗(2 * S (S D)) -∗ vplace_at (pctx_plug K (OfTy ty)) (x₀, ζm) D tid v -∗
      WP e {{ w, ⌜w = pe_tres t b (pctx_vloc K (lty_size (OfTy ty)) x₀) (syn_pmeta (pctx_get K x₀))⌝ ∗
        llctx_interp L ∗ ∃ m1: ~~ (uniq_borₛ 𝔅), ⌜uniq_bor_current m1 = pctx_get K x₀⌝ ∗
        val_at (&uniq{α} ty) m1 D tid (MLitV (ptr_value (pctx_vloc K (lty_size (OfTy ty)) x₀)
          (syn_pmeta (pctx_get K x₀)))) ∗
        vplace_at (pctx_plug K (UniqBlocked ty α)) (x₀, (pctx_vpath K, uniq_bor_ξi m1) :: ζm) D tid v }}.

  (** The two packages of a borrow: the credits of a step and the cumulative time receipt of
      a step at [⧖(S D)]. *)
  Lemma borrow_pkgs E D :
    ↑timeN ⊆ E → time_ctx -∗ ⧗(2 * S (S D)) -∗ ⧖D ={E}=∗ £(advance_credits D) ∗ ⧗(S (S (S D))).
  Proof.
    iIntros (?) "#TIME ⧗ #⧖".
    iDestruct (cumulative_time_receipt_mono (1 + (S D + S (S D))) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep 1 with "⧗") as "[⧗c ⧗]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖") as "[_ $]"; [done|].
    iModIntro. iApply (cumulative_time_receipt_mono with "⧗"). lia.
  Qed.

  (** A [&uniq] value at its depth as the place [UniqLty (OfTy ty) κ] at the same depth, paid
      with a package. *)
  Lemma ghost_uniq_to_vplace {𝔄} κ (ty: type 𝔄) m D tid v :
    time_ctx -∗ val_at (&uniq{κ} ty) m D tid v -∗ ⧗(S (S D)) ==∗
    vplace_at (UniqLty (OfTy ty) κ) (m, []) D tid v.
  Proof.
    iIntros "#TIME (%w & [% %] & #⧖ & Gho) ⧗".
    iMod (uniq_val_to_vroot with "TIME ⧖ Gho ⧗") as (?) "[⧗ Own]"; [done..|].
    iModIntro. by iFrame "∗#%".
  Qed.

  (** A mutable borrow of the leaf at the hole of [K] in [Owned] mode (at any path, below
      any number of unique borrows), at a lifetime [α] included in all enclosing borrow
      lifetimes ([pctx_blft K]); [α] need not be alive. Its fresh prophecy variable extends
      the reservations of all enclosing borrows. The unions of the path have no valid sibling
      of the hole's field ([PctxUExcl K]). *)
  Lemma borrow_wp_owned {𝔅 𝔄} `{!Sized 𝔅} E L p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      `{!PctxUExcl K} (ty: type 𝔅) t b e P :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_incl E L α (pctx_blft K) →
    elctx_sat E L (ty_outlives_E ty α) → pctx_bevalP K p t b e (lty_size (OfTy ty)) P →
    borrow_wp E L p K α ty t b e P.
  Proof.
    intros Hu Alv Inclα Out Hev tid x₀ ζm D v HP Hp.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗2 P".
    iEval (rewrite vplace_at_plug) in "P".
    iDestruct "P" as (Hwf) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The two packages: the credits, and a cumulative time receipt. *)
    iMod (borrow_pkgs with "TIME ⧗2 ⧖") as "[£ ⧗]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1)) with "£")
      as "[£a [£k £c]]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_xbacc K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & H & P & #UI & Cl)";
      [done|solve_ndisj|solve_pmeta|solve_lshape| |].
    { intros _ _. split; [done|]. left. split; [by apply sized|done]. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_hmode_le K 0. have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iEval (rewrite (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_valid K _ with "P") as %HlK; [done|].
    iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> Hb) "[Pt1 Gho1]".
    iDestruct (bytes_frz_length with "Pt1") as %Hfl.
    iDestruct (bytes_frz_aligned with "Pt1") as %Hal1.
    (* The program: the address of the hole, or the pointer to it. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']"); [iApply (Hev ⊤ G' x₀ _ HP with "G' P"); [done|by eapply pctx_mok_of_wf|done]|].
    iIntros (w) "(%Hw & G' & P)".
    (* The new borrow. *)
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    (* The bytes of the referent: a witness of the constraint of the new variable. *)
    iDestruct (bytes_frz_pbrel with "Pt1") as %Hpb.
    have Hinh := cbrel_inh_pbrel y fbs Hpb.
    iMod (ghost_var_alloc (lstate_triv y)) as (γζ) "[Ghζ Ghζ']".
    iMod (proph_loan_intro (uniq_cell_tyi y) ⊤ (uniq_cell y dh gh γζ) with "PROPH UNIQ")
      as (ζi) "Loan"; [by apply pc_cstr_uniq_inh|solve_ndisj|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cζ]".
    set ζ := uniq_prvar y ζi.
    rewrite proph_loan_unfold. iDestruct "Loan" as (wζ0) "[ζVo ζPc]".
    iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
    iDestruct (cumulative_time_receipt_mono (1 + (mh + S (pctx_vne K))) with "⧗") as "⧗";
      [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗k ⧗e]".
    iMod ("Cl" $! (UniqBlocked ty α) (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (∃ idx1, proph_bor_tok ζ (uniq_cell y dh gh γζ) idx1 ∗
        proph_idx_bor_gen α ζ idx1 (uniq_gbody α ty (syn_pmeta y) tid lK))%I
      None (λ π, bt_leaf (PlaceGhostB y ζi π)) with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [//] [] ⧖ G' P [ζtok] [ζVo ToζPc Ghζ' Pt1 Gho1 £c ⧗k]")
      as "(Own & H1 & Bor1)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { lia. }
    { rewrite (pctx_kind_owned K) //; split; [|by left].
      split; [left; apply hole_kcond_proph; [done|intros π; by rewrite Htπ /= Hb length_place_ghostb ?Hfl; [|exact sized]]|apply hole_rpin_leaf]. }
    { intros _. by right. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iDestruct ("ToζPc" with "ζtok") as "ζPc".
      iMod (proph_loan_borrow_gen_pc ⊤ α ζ (uniq_cell y dh gh γζ)
        (uniq_cellπ y fbs dh gh γζ) (uniq_gbody α ty (syn_pmeta y) tid lK)
        with "LFT UNIQ [] [ζVo ζPc] [Ghζ' Pt1 Gho1]") as (idx1) "(Tok1 & #Bor1 & Back1)";
        [solve_ndisj|iApply proph_obs_true=> π; by apply pc_cstr_cellπ
        |by rewrite proph_loan_unfold; iFrame| |].
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghζ'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "Gho1".
        iSplitR "Pt1"; [|by rewrite vbytes_frz_sized].
        iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iModIntro. iSplitR "Tok1"; [|iExists idx1; by iFrame "Tok1 Bor1"].
      rewrite (pctx_kind_owned K) // /hole_bown /= /bleaf /=. iExists (PlaceGhostB y ζi). iSplitR; [done|].
      iSplitR; [by iApply (uniq_constr_brelb with "Cζ")|].
      iSplitR; [iPureIntro; split; [apply place_ghost_bdep|exact sized]|].
      iSplitR; [iPureIntro; intros π; by apply length_place_ghostb, sized|].
      iSplitR; [iPureIntro; apply place_ghost_bpin|].
      iIntros "#†α".
      iMod (fupd_mask_mono with "(Back1 †α)") as "Lender"; [rewrite /lazyB; solve_ndisj|].
      iMod (lc_fupd_elim_later with "£c Lender") as (c wπc) "[Pc Body]".
      iDestruct (proph_ctrl_cstr_agree with "Cζ Pc") as "(Pc & %Eqc & _)".
      apply pc_cstr_inj in Eqc.
      iMod (uniq_lender_unblock with "LFT PROPH †α [Pc Body]") as (fv fbs') "[B Upd]".
      { iExists c, wπc. by iFrame. }
      iModIntro. iExists fv, fbs'. iSplitL "B"; [by iApply rfbytes_at_fbytes_at|].
      iApply (guarded_upd_mono with "[⧗k] Upd").
      iIntros "(%x & %d1 & %g1 & %Hx & Eqz & #⧖1 & Gho)".
      iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖1") as "#⧖1'";
        [rewrite /lazyE; solve_ndisj|].
      iModIntro. iExists d1, g1.
      iSplit; [iApply (persistent_time_receipt_mono with "⧖1'"); lia|].
      iExists x. by iFrame "Eqz Gho". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iDestruct "Bor1" as (idx1) "[Tok1 #Bor1]".
    iModIntro. iSplit; [done|]. iFrame "L". iExists (lK, y, ζi, dh, gh, idx1). iSplit; [done|].
    iSplitL "Tok1 Ghζ ⧗u".
    { iExists _. iSplit; [iPureIntro; split; [by rewrite (syn_pmeta_sized y sized)|rewrite -ty_val_eq; by eapply syn_val_uniq_bor_valid]|].
      iFrame "⧖".
      iSplit; [iApply "Incl"|]. iSplit; [by rewrite ty_vvalid_sized ty_bsize_eq|].
      iSplit; [rewrite vptr_ok_Sized -(ty_align_eq ty); by iPureIntro|].
      iSplit; [iPureIntro; lia|]. iExists α, γζ. iFrame "∗#". iApply guards_refl. }
    iApply (vplace_at_close with "⧖ [⧗p ⧗e]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=. lia. }
    by rewrite pctx_vrfn_blk_cons /= /blk_rfn /= decide_True.
  Qed.


  (** * Unblocking a leaf below unique borrows *)

  Lemma pctx_ne_ge {𝔅 𝔄} (K: pctx 𝔅 𝔄) e mm : e ≤ pctx_ne K e mm.
  Proof.
    induction K in e, mm |- *; simpl; [lia|auto|auto|auto| |auto| |auto..];
      specialize (IHK (e + mm + 1) 0); lia.
  Qed.

  Lemma pctx_ne_ulfts {𝔅 𝔄} (K: pctx 𝔅 𝔄) e mm : pctx_ne K e mm = e → pctx_ulfts K = [].
  Proof.
    induction K in e, mm |- *; simpl; [done|eauto|eauto|eauto| |eauto| |eauto..];
      have := pctx_ne_ge K (e + mm + 1) 0; lia.
  Qed.

  Lemma pctx_vne_ulfts {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} : pctx_vne K = 0 → pctx_ulfts K = [].
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done.
    - simpl. apply pctx_ne_ulfts.
    - simpl. have := pctx_ne_ge K 1 0. lia.
    - simpl. apply pctx_ne_ulfts.
    - simpl. have := pctx_ne_ge K 1 0. lia.
  Qed.

  (** Once [α] has ended, the leaf at the hole of [K] is unblocked (as [unblock_tctx_oplace]):
      the enclosing borrows are opened (with the credits of one of the receipts of the leaf,
      if there are any), the inheritance of the borrow is fired and settled, the
      borrows are closed at the new value of the leaf, at depths raised by the other
      receipts of the leaf ([lty_num_receipts]). The unions of the path have no valid sibling of
      the hole's field ([PctxUExcl K]): the bytes of the hole change. *)
  Lemma unblock_tctx_vplace_deep {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K}
      (ty: type 𝔅) (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (UniqBlocked ty α) +:: T)
      (p ◁ₗ pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'),
        x'.1 = pctx_wset K x.1 (pctx_get K x'.1) (vplace_blk_finb K x π) ∧ x'.2 = x.2 ∧
        vπ (pctx_get K x'.1) π = vplace_blk_fin K x π ∧ f π xl xl').
  Proof.
    iIntros (Hu Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    rewrite (lty_vnrc_plug K (UniqBlocked ty α)) /=.
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le. have Hhn': pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev. have Hm := pctx_hmode_le K 0.
    set mh := pctx_hmode K 0. set ne := pctx_vne K.
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_l. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT").
      iApply (guards_transitive with "Lα"). iApply llftl_intersect_incl_r. }
    (* The credits for the access: none below no unique borrow, otherwise from one receipt. *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D) ∗ ⧗1 ∗ ⧗(ne - 1))%I with "[⧗]" as ">(£a & ⧗b & ⧗e)".
    { destruct ne as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iMod lc_zero as "$". iFrame "⧗".
        iMod cumulative_time_receipt_0 as "$". done.
      - iDestruct (cumulative_time_receipt_sep 1 (S ne') with "⧗") as "[⧗a ⧗]".
        iDestruct (cumulative_time_receipt_sep 1 ne' with "⧗") as "[$ ⧗e]".
        iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £]";
          [solve_ndisj|].
        iModIntro. iSplitL "£".
        + iApply (lc_weaken with "£"). have := pctx_vacc_cred_le K D.
          rewrite /advance_credits. nia.
        + iApply (cumulative_time_receipt_mono with "⧗e"). lia. }
    iMod (vroot_xbacc_gen K (UniqBlocked ty α) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(_ & %Hbk & _) & Hb & P & #UI & Cl)";
      [solve_hnsl|done|solve_ndisj|by rewrite prfn_pmeta_ublk|solve_lshape| |].
    { intros _ _. split; [done|]. by right. }
    have -> : bkh = [] by apply Hbk.
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_owned K) //) in "Hb".
    iEval (rewrite /pctx_vbcloser /pctx_vbcloser_gen (pctx_kind_owned K) //) in "Cl".
    set y := pctx_get K x₀.
    set lK := pctx_vloc K (lty_size (UniqBlocked ty α)) x₀.
    (* The byte state of the leaf and its inheritance, at a fat position or not. *)
    iEval (cbn [hole_bown ltype_obownb lty_pat]) in "Hb". iDestruct "Hb" as (bπ Htπh) "Hb".
    iAssert (⌜place_rfn_bpin (blk_rfn y ζm (pctx_vpath K)) bπ⌝ ∗
      ⌜place_rfn_bdep (blk_rfn y ζm (pctx_vpath K)) bπ⌝ ∗ ⌜∀ π, length (bπ π) = syn_vbsize y⌝ ∗
      ⌜pctx_vfat K = false → syn_sized 𝔅⌝ ∗
      ([†α] ={lazyB}=∗ ∃ fv fbs, rfbytes_at ty (syn_pmeta y) lK fv fbs ∗
        guarded_upd lazyE @[ty_lft ty] (∃ d' g', ⧖((mh + S d') `max` g') ∗
          ofty_gho_b mh ty (blk_rfn y ζm (pctx_vpath K)) bπ fv fbs d' g' tid)))%I
      with "[Hb]" as "(%Hpin & %Hbd & %Hlen & %Hsz & Inh)".
    { destruct (pctx_vfat K); cbn [rleaf_bown leaf_bownb lty_rfn].
      - iDestruct "Hb" as "(_ & %Hbd & %Hl & %Hp0 & _ & Inh)". rewrite blk_rfn_wit in Hl.
        iEval (rewrite blk_rfn_wit) in "Inh". by iFrame "Inh".
      - iDestruct "Hb" as "(_ & [%Hbd %Hs] & %Hl & %Hp0 & Inh)". iSplit; [done|]. iSplit; [done|].
        iSplit; [iPureIntro; intros π; by rewrite Hl syn_vbsize_sized|]. iSplit; [done|].
        iIntros "D". iMod ("Inh" with "D") as (fv fbs) "[B U]". iModIntro. iExists fv, fbs.
        iFrame "U". by iApply fbytes_at_rfbytes_at. }
    (* Unblock the leaf: fire the inheritance of the borrow and settle it. *)
    iMod (fupd_mask_mono with "(Inh †α)") as (fv fbs) "[B Upd1]"; [rewrite /lazyB; solve_ndisj|].
    iMod (guarded_upd_run with "Hty H2 Upd1") as "(H2 & %d1 & %g1 & #⧖1 & %y1 & %Hfv & Eqz & Gho1)";
      [rewrite /lazyE; solve_ndisj|].
    rewrite (rfbytes_at_vbytes_frz _ _ _ y1); [|done]. iDestruct "B" as "[%Hpm1 Pt1]".
    iDestruct (vbytes_frz_length with "Pt1") as %Hlfb.
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hvs.
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (mh + (1 + (d1 + d1*(g1+2) + (0 + (d1+1)*(g1+1)) + 1 + 1)))
      with "£") as "[£k [£e £]]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    iDestruct (place_rfn_brel_eqz with "Eqz") as "Eqz". iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    iMod (proph_eqz_obs_by_share_b ty with "LFT Hty H2 £ Eqz Gho1") as "(#Obs1 & H2 & Gho1)".
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    have Hlfb' : ∀ π, length fbs = length (bt_bytes (tπh π)).
    { intros π. rewrite Htπh /= Hlen Hlfb Hvs. by apply syn_vbsize_pmeta. }
    (* Close the place at the unblocked state, at the maximal depths, writing the bytes. *)
    set Dn := D `max` (ne - 1 + S ((mh + S d1) `max` g1)).
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y1)) d1 g1 Dn [] 1%Qp True%I (Some fbs) (λ _, bt_leaf fbs)
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [] [] [] G' P [] [Pt1 Gho1]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { by rewrite /= !prfn_pmeta_inl /= blk_rfn_wit Hpm1. }
    { apply lty_rok_in. }
    { rewrite /Dn. lia. }
    { split; [|by left]. split; [|apply hole_rpin_leaf]. left. intros π. rewrite /= prfn_breg_in. split; [done|]. apply Hlfb'. }
    { intros _. by left. }
    { iApply (proph_obs_impl with "Obs1")=> π Hπ. injection Hπ as Hπ _. rewrite !prfn_den_inl /=. by rewrite Hπ. }
    { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. cbn [hole_bown ltype_obownb lty_pat lty_rfn].
      iExists (λ _, fbs). iSplit; [done|].
      destruct (pctx_vfat K) eqn:Hvf; cbn [rleaf_bown leaf_bownb].
      - iExists y1, fbs. iSplit; [done|]. iSplit; [iPureIntro; by rewrite Hpm1|].
        iSplit; [done|]. iFrame "Pt1". by iApply bi.laterN_intro.
      - iExists y1, fbs. iSplit; [done|]. iSplit; [done|].
        have ? : Sized 𝔅 := Hsz eq_refl. rewrite /ofty_owned_atb /bkfrz -vbytes_frz_sized.
        iFrame "Pt1". by iApply bi.laterN_intro. }
    have Hin' := pctx_in_bset K x₀ 0 fbs Hin.
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K (pctx_xset K x₀ (Some fbs)) y1, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [by apply (lty_wf_plug_leaf K (UniqBlocked ty α))|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { rewrite (lty_vnrc_plug K (OfTy ty)) /=. iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      by rewrite pctx_get_set // pctx_vrfn_set. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Heq Hf].
    injection Heq as Heq1 Heq2.
    rewrite /= pctx_get_set //. split; [|split; [done|split; [|done]]].
    - rewrite /pctx_wset pctx_bset_set //. f_equal. rewrite /vplace_blk_finb /= -/y.
      cbn [lty_rfn] in Hagr. fold y in Hagr. have Hw := blk_rfn_wit y ζm (pctx_vpath K).
      revert Hpin Hbd Hagr Heq2 Hw.
      destruct (blk_rfn y ζm (pctx_vpath K)) as [y'|x0 fπ fb]; intros Hpin Hbd Hagr Heq2 Hw.
      + (* Nothing was lent: the bytes do not change. *)
        simpl in Hw. subst y'.
        have Hc : ∀ π', bπ π' = bπ inhabitant.
        { intros π'. apply (Hbd [] I). intros ? []%elem_of_nil. }
        have HB : pctx_bagree K x₀ (bπ inhabitant).
        { apply (proj1 Hagr); [intros k π'; by rewrite prfn_bmask_inl|].
          intros π'. by rewrite Htπh /= Hc. }
        rewrite -(Hlen inhabitant) (pctx_bset_bget_agree K x₀ _ HB) -Heq2 Hc /=.
        by destruct HB as [-> _].
      + by rewrite -(Hpin π) Heq2.
    - rewrite /vplace_blk_fin /=. symmetry. exact Heq1.
  Qed.

  Lemma unblock_tctx_oplace_deep {𝔅 𝔄 𝔄l 𝔄l'} p n α (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxUExcl K} (ty: type 𝔅)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_uend K = None →
    lctx_lft_alive E L (pctx_lft K ⊓ ty_lft ty) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗown{n} pctx_plug K (UniqBlocked ty α) +:: T)
      (p ◁ₗown{n} pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'),
        x'.1 = pctx_wset (POwn n K) x.1 (pctx_get K x'.1.2) (oplace_blk_finb K x π) ∧ x'.2 = x.2 ∧
        vπ (pctx_get K x'.1.2) π = oplace_blk_fin K x π ∧ f π xl xl').
  Proof.
    have ? : PctxUExcl (POwn n K) by exact PctxUExcl0.
    intros. eapply unblock_tctx_impl; [|by apply (unblock_tctx_vplace_deep _ _ (POwn n K))].
    intros π [x xl] [x' xl'] (Hx & Hζ & Hv & Hf). split_and!; [exact Hx|done|exact Hv|done].
  Qed.

  Lemma pctx_uend_ulfts_ne {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_uend K = Some κ → pctx_ulfts K ≠ [].
  Proof. intros Hu. have := pctx_uend_ulfts K κ Hu. destruct (pctx_ulfts K); [|done]. by intros ?%not_elem_of_nil. Qed.

  (** * Mutable borrow of the whole referent of a unique borrow below unique borrows

      E.g. [&mut **b] for [b: Box<&mut i32>]: the hole is in [Uniq κ] mode; the referent of the
      borrow at [κ] is reborrowed ([uniq_body_lift_reborrow]) and the hole becomes
      [UniqBlocked] in [Uniq] mode, a compound body of one node ([uniq_blocked_uniq]). *)

  Lemma pctx_hmode_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ m : pctx_uend K = Some κ → pctx_hmode K m = 0%nat.
  Proof.
    induction K in m |- *; simpl; [done|auto|auto|auto| |auto|auto|auto..].
    destruct K; [done|..]; intros; by apply IHK.
  Qed.

  (** The reborrow, at [α], of the body of a unique borrow (at [κ ⊒ α]) of a leaf at its
      current value [y]: the body becomes a compound body of one node ([ofty_uniq_cpd]), whose
      leaf is borrowed as an [Owned 0] leaf (as [borrow_wp_fat]); the body is closed at the
      blocked node ([uniq_blocked_uniq]), its prophecy variable reserved on that of the
      reborrow. The token of the new variable is given out, for the closer of an access (which
      reserves the enclosing bodies on it), and comes back to the second part, which gives the
      body of the reborrow. *)
  Lemma uniq_body_lift_reborrow {𝔄} κ ξi α (ty: type 𝔄) y d g tid l G :
    Timeless G →
    llft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ (G &&{↑NllftG}&&> @[α]) -∗ α ⊑ κ -∗ α ⊑ ty_lft ty -∗
    ⧖(S d `max` g) -∗ G -∗ £1 -∗ £1 -∗ ofty_uniq κ ξi ty (PlaceIn y) d g tid l ={⊤}=∗
    ∃ ζi γζ, ⟨π, sem_pmeta (π (uniq_prvar y ζi)).1 = syn_pmeta y⟩ ∗
      ghost_var γζ (1/2) (lstate_triv y) ∗ 1:[uniq_prvar y ζi] ∗
      (1:[uniq_prvar y ζi] ={⊤}=∗ uniq_blocked_uniq κ ξi ty α (PlaceGhost y ζi) d g tid l ∗ G ∗
        ∃ idx1, proph_bor_tok (uniq_prvar y ζi) (uniq_cell y d g γζ) idx1 ∗
          proph_idx_bor_gen α (uniq_prvar y ζi) idx1 (uniq_gbody α ty (syn_pmeta y) tid l)).
  Proof.
    iIntros (?) "#LFT #PROPH #UNIQ #Gα #Iακ #Iαt #⧖ G £1 £2 H".
    iAssert (G &&{↑NllftG}&&> @[κ])%I as "#Gκ". { iApply (guards_transitive with "Gα Iακ"). }
    iMod (ofty_uniq_cpd with "LFT PROPH UNIQ Gκ G H") as "[C G]"; [solve_ndisj|].
    iMod (fractional.frac_split_guard_in_half NllftG G G with "G []")
      as (γh) "[A [B [#Gh #Back]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[κ])%I as "#Aκ". { iApply (guards_transitive with "Gh Gκ"). }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[ty_lft ty])%I as "#Bty".
    { iApply (guards_transitive with "Gh"). iApply (guards_transitive with "Gα Iαt"). }
    iMod (cpd_rebody_gen with "LFT PROPH UNIQ Aκ A C")
      as (κp x₀ tπ0) "(%Hcm & _ & #Inclp & _ & Upd & Close)"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£1 Upd") as "Upd".
    iMod (guarded_upd_run with "Bty B Upd") as "(B & _ & %tπ1 & _ & N)"; [solve_ndisj|].
    iDestruct "N" as (bπ Htπ x' fbs -> ? Hb) "[Pt Gho]".
    iDestruct (vbytes_frz_pbrel with "Pt") as %Hpb.
    have Hinh := cbrel_inh_pbrel y fbs Hpb.
    iMod (ghost_var_alloc (lstate_triv y)) as (γζ) "[Ghζ Ghζ']".
    iMod (proph_loan_intro (uniq_cell_tyi y) ⊤ (uniq_cell y d g γζ) with "PROPH UNIQ")
      as (ζi) "Loan"; [by apply pc_cstr_uniq_inh|solve_ndisj|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cζ]".
    set ζ := uniq_prvar y ζi.
    rewrite proph_loan_unfold. iDestruct "Loan" as (wζ0) "[ζVo ζPc]".
    iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
    iDestruct (proph_constr_obs with "Cζ") as "#Oζ".
    iModIntro. iExists ζi, γζ. iFrame "Ghζ ζtok".
    iSplitR; [iApply (proph_obs_impl with "Oζ")=> π Hπ; exact (proj1 Hπ)|].
    iIntros "ζtok".
    iMod ("Close" $! (leaf_cnode ty) (PatUniqBlocked α) (inl (PlaceGhost y ζi)) d g [ζ] 1%Qp
      (∃ idx1, proph_bor_tok ζ (uniq_cell y d g γζ) idx1 ∗
        proph_idx_bor_gen α ζ idx1 (uniq_gbody α ty (syn_pmeta y) tid l))%I
      with "[%] [%] [] [ζtok] [ζVo ToζPc Ghζ' Pt Gho £2]") as "(C & A & Bor1)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { by rewrite !prfn_pmeta_inl. }
    { iApply (proph_obs_impl with "Oζ")=> π Hπ. rewrite !prfn_den_inl /= sem_pmeta_vπ.
      exact (proj1 Hπ). }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iDestruct ("ToζPc" with "ζtok") as "ζPc".
      iMod (proph_loan_borrow_gen_pc ⊤ α ζ (uniq_cell y d g γζ)
        (uniq_cellπ y fbs d g γζ) (uniq_gbody α ty (syn_pmeta y) tid l)
        with "LFT UNIQ [] [ζVo ζPc] [Ghζ' Pt Gho]") as (idx1) "(Tok1 & #Bor1 & Back1)";
        [solve_ndisj|iApply proph_obs_true=> π; by apply pc_cstr_cellπ
        |by rewrite proph_loan_unfold; iFrame| |].
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghζ'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. by iFrame "Gho Pt ⧖". }
      iModIntro. iExists (λ π, bt_leaf (PlaceGhostB y ζi π)).
      iSplitR.
      { iApply proph_obs_impl; [|by iApply (uniq_constr_brelb with "Cζ")]. intros π Hπ.
        rewrite prfn_den_inl. exact Hπ. }
      iSplitR.
      { iPureIntro. split.
        - intros ζl. rewrite prfn_rsv_inl=> Hr. apply (proph_dep_constr bt_leaf).
          by apply place_ghost_bdep.
        - intros π. by rewrite prfn_bpins_t_inl. }
      iSplitR; [iNext; iApply pat_ok_uniq_blocked; iApply (llftl_incl_trans with "Iακ Inclp")|].
      iSplitR "Tok1"; [|iExists idx1; by iFrame "Tok1 Bor1"].
      iNext. destruct Hcm as (Hm0 & _ & _). rewrite prfn_pmeta_inl /= in Hm0. rewrite -Hm0.
      iApply (cpd_contents_blk_leaf κp ty α (PlaceGhost y ζi) (λ π, bt_leaf (PlaceGhostB y ζi π))
        d g tid l with "⧖").
      rewrite /leaf_cnode /= /bleaf /=. iExists (PlaceGhostB y ζi). iSplitR; [done|].
      iSplitR; [by iApply (uniq_constr_brelb with "Cζ")|].
      iSplitR; [iPureIntro; apply place_ghost_bdep|].
      iSplitR; [iPureIntro; intros π; by rewrite length_place_ghostb_v|].
      iSplitR; [iPureIntro; apply place_ghost_bpin|].
      iSplitR. { iApply (proph_obs_impl with "Oζ")=> π [Hπ _]. exact Hπ. }
      iIntros "#†α".
      iMod (fupd_mask_mono with "(Back1 †α)") as "Lender"; [rewrite /lazyB; solve_ndisj|].
      iMod (lc_fupd_elim_later with "£2 Lender") as (c wπc) "[Pc Body]".
      iDestruct (proph_ctrl_cstr_agree with "Cζ Pc") as "(Pc & %Eqc & _)".
      apply pc_cstr_inj in Eqc.
      iMod (uniq_lender_unblock with "LFT PROPH †α [Pc Body]") as (fv fbs') "[B Upd]".
      { iExists c, wπc. by iFrame. }
      iModIntro. iExists fv, fbs'. iFrame "B".
      iApply (guarded_upd_mono with "[] Upd").
      iIntros "(%x & %d1 & %g1 & %Hx & Eqz & #⧖1 & Gho) !>". iExists d1, g1. iFrame "⧖1".
      iExists x. by iFrame "Eqz Gho". }
    iMod (fupd_mask_mono with "(Back A B)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "C Bor1".
  Qed.

  (** The reborrow of the whole referent of the innermost borrow (in [Uniq κ] mode), of any
      type (e.g. a slice, [&mut *s] for [s: &mut [T]]; its type has valid pointers,
      [syn_vsized], by the node of the borrow, [pctx_vptrs_uend_vsized]): the new borrow is the pointer to the
      referent itself ([pctx_vptr]: the root pointer, or the pointer loaded from its cell; a
      fat pointer for a slice), at the metadata of the referent
      ([design_docs/deep-projection-rules.md]). *)
  Lemma borrow_wp_uniq {𝔅 𝔄} E L p α κ (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      (ty: type 𝔅) t b e P :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K ⊓ α) → lctx_lft_incl E L α (pctx_blft K) →
    elctx_sat E L (ty_outlives_E ty α) → pctx_bevalP K p t b e (lty_size (OfTy ty)) P →
    borrow_wp E L p K α ty t b e P.
  Proof.
    intros Hu Alv Inclα Out Hev tid x₀ ζm D v HP Hp.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗2 P".
    iEval (rewrite vplace_at_plug) in "P".
    iDestruct "P" as (Hwf) "(#⧖ & ⧗p & Own)". have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    have Hκ := pctx_uend_ulfts K κ Hu.
    (* The two packages: the credits, and a cumulative time receipt. *)
    iMod (borrow_pkgs with "TIME ⧗2 ⧖") as "[£ ⧗]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_incl_trans; [iApply llftl_intersect_incl_l|]. iApply guards_refl. }
    iAssert (fractional.half γh &&{↑NllftG}&&> @[α])%I as "#Hα".
    { iApply (guards_transitive with "Ghalf"). iApply (guards_transitive with "Alv").
      iApply llftl_intersect_incl_r. }
    set y := pctx_get K x₀.
    iDestruct (lc_weaken (pctx_vacc_cred K D + (1 + 1)) with "£")
      as "[£a [£c1 £c2]]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & H & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite (pctx_kind_uniq K κ) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite ltype_own_gcp_uniq) in "H".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set ξi := pctx_hξi K x₀.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_uend_valid K κ with "P") as %HlK; [done|].
    iDestruct (pctx_vbptrs_uend_vsized K κ with "P") as %Hvs; [done|].
    iDestruct (pctx_vbptrs_uend_vptr K κ with "P") as "#Vpk"; [done|].
    iDestruct "H" as (? idx -> [_ Hpmv]) "Body".
    have Hv: ty_vvalid ty lK y by apply ty_vvalid_intro_vbsize.
    (* The program: the pointer to the hole, or its address. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']"); [iApply (Hev ⊤ G' x₀ _ HP with "G' P"); [done|by eapply pctx_mok_of_wf|done]|].
    iIntros (w) "(%Hw & G' & P)".
    (* The reborrow, its variable reserving that of the borrow. *)
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iDestruct (cumulative_time_receipt_mono (1 + S (pctx_vne K)) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗e]".
    iAssert (α ⊑ κ)%I as "#Iακ".
    { iApply (llftl_incl_trans with "Inclα"). iApply pctx_blft_incl; [apply pctx_no_shr_holds|done]. }
    iAssert (⧖(S dh `max` gh))%I as "#⧖h".
    { iApply (persistent_time_receipt_mono with "⧖"). lia. }
    iMod (uniq_body_lift_reborrow κ ξi α ty y dh gh tid lK (fractional.half γh)
      with "LFT PROPH UNIQ Hα Iακ Incl ⧖h H2 £c1 £c2 [Body]")
      as (ζi γζ) "(#Obsζ & Ghζ & ζtok & Lift)".
    { iExists y, idx. by iFrame "Body". }
    set ζ := uniq_prvar y ζi.
    iMod ("Cl" $! (UniqBlocked ty α) (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (fractional.half γh ∗ ∃ idx1, proph_bor_tok ζ (uniq_cell y dh gh γζ) idx1 ∗
        proph_idx_bor_gen α ζ idx1 (uniq_gbody α ty (syn_pmeta y) tid lK))%I
      None tπh with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [] [] ⧖ G' P [ζtok] [Lift]")
      as "(Own & H1 & H2 & Bor1)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { lia. }
    { done. }
    { intros Hx. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx. }
    { iApply (proph_obs_impl with "Obsζ")=> π Hπ. rewrite !prfn_den_inl /=.
      by rewrite sem_pmeta_vπ. }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iMod ("Lift" with "ζtok") as "(U & $ & $)". iModIntro.
      rewrite ltype_own_gcp_uniq ltype_own_uniq_iv /=. iExact "U". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iDestruct "Bor1" as (idx1) "[Tok1 #Bor1]".
    iModIntro. iSplit; [done|]. iFrame "L". iExists (lK, y, ζi, dh, gh, idx1). iSplit; [done|].
    iSplitL "Tok1 Ghζ ⧗u".
    { iExists _. iSplitR.
      { iPureIntro. split; [done|]. rewrite -ty_val_eq. apply syn_val_uniq_bor_gen. split; [done|].
        have := ptr_val_vvalid ty lK y Hv. rewrite /ptr_val.
        destruct (decide (ptr_valid lK)); [|done].
        destruct (syn_pmeta y); [done|..]; destruct (decide _); naive_solver. }
      iFrame "⧖".
      iSplit; [iApply "Incl"|]. iSplit; [done|]. iSplit; [done|].
      iSplit; [iPureIntro; lia|]. iExists α, γζ. iFrame "∗#". iApply guards_refl. }
    iApply (vplace_at_close with "⧖ [⧗p ⧗e]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /=. lia. }
    by rewrite pctx_vrfn_blk_cons /= /blk_rfn /= decide_True.
  Qed.

  (** * The mutable borrow

      A mutable borrow of the leaf [OfTy ty] at the hole of [K], on any path of fields, sums,
      owned pointers and unique borrows ([PctxNoShr]: no shared reference and no resolved
      unique borrow on the path, structurally; the siblings below a unique borrow are simple
      by the well-formedness of the place, [lty_wf]), rooted at
      an owned pointer ([p ◁ₗown{n} …]) or a unique borrow value ([PctxVRoot]), at a given
      lifetime [α]: the new borrow is [&uniq{α} ty], the leaf becomes [UniqBlocked ty α] until
      [α] ends, and the blocking map records the prophecy variable of the new borrow at the
      path of the hole. Side conditions: the type outlives [α]; [α] is included in all
      enclosing borrow lifetimes ([pctx_blft K]); the lifetimes to access the hole are alive
      ([pctx_lft]), and so is [α] if the hole is the whole referent of the innermost unique
      borrow ([pctx_uend K = Some κ], e.g. [&mut **x]: that borrow is reborrowed,
      [borrow_wp_uniq]); otherwise the leaf is borrowed in [Owned] mode
      ([borrow_wp_owned]) and [α] need not be alive ([pctx_balv K α = static]). *)
  Definition pctx_balv {𝔅 𝔄} (K: pctx 𝔅 𝔄) (α: lft) : lft :=
    match pctx_uend K with Some _ => α | None => static end.
  (* The rule, [type_borrow_place_instr], is below, after the facts of fat holes. *)


  (** ** Facts of a hole at a fat position along a tail path *)

  Lemma pctx_fat_pmeta {𝔅 𝔄} (K: pctx 𝔅 𝔄) b x :
    pctx_fat K b = true → syn_pmeta (pctx_get K x) = syn_pmeta x.
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH]; simpl; try done;
      [|by apply IH].
    destruct u; [|done]. destruct la; [|by rewrite andb_false_r]. simpl. intros Hf.
    rewrite (IH _ Hf). exact (eq_sym (syn_pmeta_tstruct (L:=L) (𝔄l:=𝔄lb) x)).
  Qed.

  Lemma pctx_fat_uend_none {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_fat K b = true → pctx_uend K = None.
  Proof.
    induction K; simpl; try done; try by apply IHK. intros Hf. apply andb_prop in Hf as [_ Hf]. by apply IHK.
  Qed.

  Lemma pctx_fat_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) b n x l :
    pctx_fat K b = true → ptr_valid_range l (syn_vbsize x) →
    ptr_valid_range (pctx_thin_ptr K n x l) (syn_vbsize (pctx_get K x)).
  Proof.
    induction K as [|𝔅 𝔄lb 𝔄f 𝔄la L u lb K IH la| | | | | | | | | | |? ? tyo κo κlo K IH|Ba Aa ka Hka tya wa K IH|𝔅 𝔄s ltS0 pxS wS K IH] in x, l |- *; simpl; try done;
      [|by apply IH].
    intros Hf Hl. apply andb_prop in Hf as [_ Hf]. apply IH; [done|].
    by apply struct_field_vbound.
  Qed.

  (** The validity of a pointer to the value [y] of a hole at a fat position, of a type with a
      length, from root bytes. *)
  Lemma fat_vvalid {𝔅} (ty: type 𝔅) l y :
    syn_kind 𝔅 ≠ MKThin → ty_vsize ty y = syn_vbsize y → ptr_valid_range l (syn_vbsize y) →
    pm_valid (syn_pmeta y) → ty_vvalid ty l y.
  Proof.
    intros Hk Hsz Hl Hpm. destruct (decide (syn_sized 𝔅)) as [Hs|Hs].
    { by rewrite syn_kind_sized in Hk. }
    rewrite ty_vvalid_unsized // Hsz. by split.
  Qed.

  (** ** Holes on a tail path below the last pointer step

      [pctx_ltail K]: the hole is on a tail path ([pctx_fat]) below the last pointer step of
      [K], an owned pointer (the whole pointee included) or a unique borrow (a nonempty tail
      path: the whole referent is in [Uniq] mode), at any depth. The hole is then at a fat position in [Owned] mode
      ([pctx_ltail_vfat], [pctx_ltail_uend]), and the pointer to it ([pctx_vptr]) is the root
      pointer, the loaded pointer, or the address of the hole with the metadata of the root or
      of the loaded pointer ([widen]; [pctx_ltail_ptail]). *)
  Fixpoint pctx_ltail {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    match K with
    | PHole | PShr _ _ | PResUniq _ _ => false
    | GPField _ _ _ K _ | PSum _ _ _ _ K | PUnionF _ _ _ _ _ K | POpened _ _ _ K => pctx_ltail K
    | PConcatL K _ _ | PConcatR _ K _ | PElem _ K | PAsSlice _ _ K | PAsArray _ _ _ K
    | PSliceAt _ _ _ K => pctx_ltail K
    | GPOwn _ _ K => pctx_fat K true || pctx_ltail K
    | PUniq _ K => negb (pctx_holeb K) && pctx_fat K true || pctx_ltail K
    end.

  Lemma pctx_ltail_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_ltail K = true → pctx_uend K = None.
  Proof.
    induction K; simpl; intros H; try done; try by apply IHK.
    - apply orb_prop in H as [H|H]; [by apply (pctx_fat_uend_none _ true)|by apply IHK].
    - apply orb_prop in H as [H|H].
      + apply andb_prop in H as [Hb H]. destruct K; try done; by apply (pctx_fat_uend_none _ true) in H.
      + destruct K; [done|..]; by apply IHK.
  Qed.

  Lemma pctx_ltail_hfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) v : pctx_ltail K = true → pctx_hfat K v = true.
  Proof.
    induction K in v |- *; simpl; intros H; try done; try by apply IHK.
    - apply orb_prop in H as [H|H]; [by apply pctx_fat_hfat|by apply IHK].
    - apply orb_prop in H as [H|H]; [apply andb_prop in H as [_ H]; by apply pctx_fat_hfat|by apply IHK].
  Qed.

  (** A hole whose exclusive bytes the frame sees is in the field of a union: not at a fat
      position. *)
  Lemma pctx_xseen_hfat_gen {𝔅 𝔄} (K: pctx 𝔅 𝔄) v : pctx_xseen K → pctx_hfat K v = false.
  Proof.
    induction K in v |- *; simpl; intros Hx; try done; try by apply IHK.
    destruct (pctx_in_region K) eqn:Hr; [by apply pctx_hfat_region_false; rewrite Hr|by apply IHK].
  Qed.

  Lemma pctx_ltail_xseen {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_ltail K = true → pctx_xseen K = false.
  Proof.
    intros Ht. destruct (pctx_xseen K) eqn:Hx; [|done].
    have H := pctx_xseen_hfat_gen K true (Is_true_eq_left _ Hx). by rewrite (pctx_ltail_hfat K true Ht) in H.
  Qed.

  Lemma pctx_ltail_vfat {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} : pctx_ltail K = true → pctx_vfat K = true.
  Proof.
    rename select (PctxVRoot K) into HR. destruct K; simpl; intros H; try done.
    - apply orb_prop in H as [H|H]; [by apply pctx_fat_hfat|by apply pctx_ltail_hfat].
    - destruct (pctx_holeb K) eqn:Hb; [destruct K; simpl in *; done|].
      apply orb_prop in H as [H|H]; [apply andb_prop in H as [_ H]; by apply pctx_fat_hfat|by apply pctx_ltail_hfat].
  Qed.

  (** The location of the hole is valid at the size of its value, and its metadata is valid
      (the cell of the last pointer, [ptr_bkcell_valid]). *)
  Lemma pctx_ptrs_ltail_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x l :
    pctx_ltail K = true →
    pctx_ptrs K n x l -∗ ⌜ptr_valid_range (pctx_thin_ptr K n x l) (syn_vbsize (pctx_get K x)) ∧
      pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    induction K in x, l |- *; simpl; intros Ht; try done;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK).
    - iIntros "(Pt & %Hv & _ & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IHK].
      iDestruct (ptr_bkcell_valid with "Pt") as %[_ Hpm]. iPureIntro.
      split; [by apply (pctx_fat_valid K true)|by rewrite (pctx_fat_pmeta K true)].
    - iIntros "(Pt & [%Hv _] & _ & Ptrs)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply IHK].
      apply andb_prop in Hf as [_ Hf].
      iDestruct (ptr_bkcell_valid with "Pt") as %[_ Hpm]. iPureIntro.
      split; [by apply (pctx_fat_valid K true)|by rewrite (pctx_fat_pmeta K true)].
  Qed.

  Lemma pctx_vptrs_ltail_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x :
    pctx_ltail K = true → pm_valid (pctx_vrmeta K x) →
    pctx_vptrs K n x -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x)) ∧
      pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    rename select (PctxVRoot K) into HR. intros Ht Hpm.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ K|𝔅 𝔄' κ K|𝔅 𝔄' κ K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done; simpl in *.
    - iIntros "(%Hv & _ & P)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply (pctx_ptrs_ltail_valid with "P")].
      iPureIntro. split; [by apply (pctx_fat_valid K true)|by rewrite (pctx_fat_pmeta K true)].
    - iIntros "([%Hv _] & _ & P)". apply orb_prop in Ht as [Hf|Ht]; [|by iApply (pctx_ptrs_ltail_valid with "P")].
      apply andb_prop in Hf as [_ Hf].
      iPureIntro. split; [by apply (pctx_fat_valid K true)|by rewrite (pctx_fat_pmeta K true)].
  Qed.

  Lemma pctx_ltail_ptail {𝔅 𝔄} (K: pctx 𝔅 𝔄) c : pctx_ltail K = true → pctx_ptail K c.
  Proof.
    induction K in c |- *; simpl; intros H; try done; try by apply IHK.
    - apply orb_prop in H as [H|H]; [by apply pctx_fat_ptail|by apply IHK].
    - apply orb_prop in H as [H|H]; [apply andb_prop in H as [_ H]; by apply pctx_fat_ptail|by apply IHK].
  Qed.

  Lemma pctx_vbptrs_ltail_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x bss :
    pctx_ltail K = true → pm_valid (pctx_vrmeta K x) →
    pctx_vbptrs K n x bss -∗ ⌜ptr_valid_range (pctx_vloc K n x) (syn_vbsize (pctx_get K x)) ∧
      pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof. iIntros (??) "P". iApply pctx_vptrs_ltail_valid; [done..|]. by iApply pctx_vbptrs_vptrs. Qed.

  (** The metadata of the whole referent of the innermost unique borrow is valid: it is that
      of the pointer cell of the borrow. *)
  Lemma pctx_ptrs_uend_pm_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ n x l :
    pctx_uend K = Some κ → pctx_ptrs K n x l -∗ ⌜pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    induction K in x, l |- *; simpl; try done; intros Hu;
      try (iIntros "Ptrs"; by iApply IHK); try (iIntros "(_ & Ptrs)"; by iApply IHK);
      try (iIntros "(_ & _ & Ptrs)"; by iApply IHK); try (iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK).
    destruct K; simpl in *;
      [iIntros "(C & _ & _)"; by iDestruct (ptr_bkcell_valid with "C") as %[_ ?]|..];
      iIntros "(_ & _ & _ & Ptrs)"; by iApply IHK.
  Qed.

  Lemma pctx_vbptrs_uend_pm_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} κ n x bss :
    pctx_uend K = Some κ → pctx_vbptrs K n x bss -∗ ⌜pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    rename select (PctxVRoot K) into HR.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|];
      try done; simpl; intros Hu;
      try (destruct K; [by iIntros "[(_ & _ & %) _]"|..]);
      iIntros "(_ & _ & P)"; iDestruct (pctx_bptrs_ptrs with "P") as "P";
      by iApply (pctx_ptrs_uend_pm_valid with "P").
  Qed.

  (** The metadata of the referent of the root pointer is valid: the pointee of a root box or
      the referent of a root unique borrow (thin otherwise). *)
  Lemma pctx_vbptrs_vrmeta_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) n x bss :
    pctx_vbptrs K n x bss -∗ ⌜pm_valid (pctx_vrmeta K x)⌝.
  Proof.
    destruct K as [| |𝔅 𝔄' ? n' K| |𝔅 𝔄' κ' K|𝔅 𝔄' κ' K|𝔅 𝔄' κ' K| | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|];
      simpl; try (iIntros "_"; iPureIntro; exact I).
    - iIntros "([_ %H] & _)". by iPureIntro.
    - iIntros "((_ & _ & %H) & _)". by iPureIntro.
  Qed.

  (** The metadata of the hole is valid at the whole referent of a unique borrow and at the end
      of the allocation. *)
  Lemma pctx_vbptrs_hole_pm_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxVRoot K} n x bss :
    is_Some (pctx_uend K) ∨ pctx_ltail K = true →
    pctx_vbptrs K n x bss -∗ ⌜pm_valid (syn_pmeta (pctx_get K x))⌝.
  Proof.
    iIntros ([[κ Hu]|Ht]) "P"; [by iApply (pctx_vbptrs_uend_pm_valid K κ n x bss Hu with "P")|].
    iDestruct (pctx_vbptrs_vrmeta_valid with "P") as %Hrm.
    iDestruct (pctx_vbptrs_ltail_valid K n x bss Ht Hrm with "P") as %[_ ?]. by iPureIntro.
  Qed.

  (** The metadata of the root pointer is valid. *)
  Lemma vroot_own_vrmeta_valid {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} lt r x ζm D
      tid v :
    pctx_hnsl K → lty_wf (pctx_plug K lt) → prfn_pmeta r = syn_pmeta (pctx_get K x) →
    vroot_own (pctx_plug K lt) (pctx_vrfn K x ζm r) D tid v -∗ ⌜pm_valid (pctx_vrmeta K x)⌝.
  Proof.
    rename select (PctxVRoot K) into HR.
    intros Hh Hwf. have HN : PctxSwf K by apply (pctx_swf_of_wf K lt Hh Hwf). clear Hh Hwf.
    destruct K as [| |𝔅 𝔄' ? n K| |𝔅 𝔄' κ K| | | | | | | |? ? tyo κo κlo K|Ba Aa ka Hka tya wa Ka|]; try done; intros Hpm; rewrite /=.
    - iDestruct 1 as (d g _ Hok) "_". iPureIntro. apply oroot_ok_pm_valid in Hok. move: Hok.
      rewrite -/(prfn_pmeta _) pctx_rfn_pmeta_get //;
        [by apply pctx_swf_c|by apply pctx_tpmok_c].
    - iDestruct 1 as (d g _) "(_ & %Hvr & _)". iPureIntro.
      apply ty_vvalid_pm_valid in Hvr. move: Hvr.
      rewrite -/(prfn_pmeta _) pctx_rfn_pmeta_get //;
        [by apply pctx_swf_c|by apply pctx_tpmok_c].
  Qed.

  (** ** Borrowing a leaf at a fat hole *)

  (** The leaf at a fat position on a tail path below the last pointer step (an owned pointer,
      the whole pointee included, or a unique borrow, [pctx_ltail], at any depth) of a type
      with a length is borrowed at [α] ([α] need not be alive): the unique borrow is the fat
      pointer to the hole ([pctx_vptr]: the root pointer for the whole pointee of the root box,
      the loaded pointer for the whole pointee of a nested box, otherwise the address of the
      hole and the metadata of the last pointer), its body the root bytes of the leaf at its
      metadata; the leaf becomes blocked, its inheritance gives back root bytes of that
      metadata (as [borrow_wp_owned] for a sized leaf). *)
  Lemma borrow_wp_fat {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} `{!PctxUExcl K}
      α (ty: type 𝔅) t b e P :
    pctx_ltail K = true → syn_kind 𝔅 ≠ MKThin →
    lctx_lft_alive E L (pctx_lft K) → lctx_lft_incl E L α (pctx_blft K) →
    elctx_sat E L (ty_outlives_E ty α) → pctx_bevalP K p t b e (lty_size (OfTy ty)) P →
    borrow_wp E L p K α ty t b e P.
  Proof.
    intros Ht Hk Alv Inclα Out Hev tid x₀ ζm D v HP Hp.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗2 P".
    iEval (rewrite vplace_at_plug) in "P".
    iDestruct "P" as (Hwf) "(#⧖ & ⧗p & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    have Hfat := pctx_ltail_vfat K Ht.
    have Hu := pctx_ltail_uend K Ht.
    set y := pctx_get K x₀.
    iDestruct (vroot_own_vrmeta_valid K with "Own") as %Hpmv; [solve_hnsl|done|solve_pmeta|].
    iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#Incl".
    iDestruct (Inclα with "L E") as "#Inclα".
    iDestruct (Alv with "LCNT L E") as "#Alv".
    (* The two packages: the credits, and a cumulative time receipt. *)
    iMod (borrow_pkgs with "TIME ⧗2 ⧖") as "[£ ⧗]"; [solve_ndisj|].
    iMod (llctx_interp_make_guarded_lft with "Alv L") as (γh)
      "(H1 & H2 & #Ghalf & #Hu & #Halfback)"; [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + (D + 1)) with "£")
      as "[£a [£k £c]]"; [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (OfTy ty) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & #(%Hbk & _) & H & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    have -> : bkh = [] by apply Hbk; rewrite Hfat.
    destruct Hdh as (Hdh & Hgh & Hin).
    have Hm := pctx_hmode_le K 0.
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    iEval (rewrite Hfat (pctx_kind_owned K) //) in "H". iEval (rewrite /hole_bown) in "H".
    iEval (rewrite /pctx_vbcloser_gen Hfat (pctx_kind_owned K) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set mh := pctx_hmode K 0.
    set lK := pctx_vloc K (lty_size (OfTy ty)) x₀.
    iDestruct (pctx_vbptrs_ltail_valid K with "P") as %[HlK Hpmy]; [done|done|].
    iEval (simpl) in "H". iDestruct "H" as (bπ Htπ ? fbs -> ? Hb) "[Pt1 Gho1]".
    iDestruct (vbytes_frz_vsize with "Pt1") as %Hsz.
    iDestruct (vbytes_frz_length with "Pt1") as %Hfl.
    iAssert ⌜thin_ptr_aligned lK (mty_align (ty_vmty ty y))⌝%I as %Hal1; [by iDestruct "Pt1" as "[$ _]"|].
    have Hv: ty_vvalid ty lK y by apply fat_vvalid.
    (* The program: the fat pointer to the hole, or its address. *)
    iApply wp_fupd.
    iApply (wp_wand with "[P G']"); [iApply (Hev ⊤ G' x₀ _ HP with "G' P"); [done|by eapply pctx_mok_of_wf|done]|].
    iIntros (w) "(%Hw & G' & P)".
    (* The new borrow. *)
    iDestruct (lc_weaken mh with "£k") as "£k"; [lia|].
    iMod (lc_fupd_elim_laterN with "£k Gho1") as "Gho1".
    iDestruct (bi.persistent_entails_r _ _ (bi.wand_entails _ _ (ty_gho_own_pm_vtable ty y _ _ _)) with "Gho1") as "[Gho1 #Vtable1]".
    iDestruct (vptr_ok_intro ty lK y Hal1 with "Vtable1") as "#Vpk".
    (* The bytes of the referent: a witness of the constraint of the new variable. *)
    iDestruct (vbytes_frz_pbrel with "Pt1") as %Hpb.
    have Hinh := cbrel_inh_pbrel y fbs Hpb.
    iMod (ghost_var_alloc (lstate_triv y)) as (γζ) "[Ghζ Ghζ']".
    iMod (proph_loan_intro (uniq_cell_tyi y) ⊤ (uniq_cell y dh gh γζ) with "PROPH UNIQ")
      as (ζi) "Loan"; [by apply pc_cstr_uniq_inh|solve_ndisj|].
    iDestruct (proph_loan_constr with "Loan") as "[Loan #Cζ]".
    set ζ := uniq_prvar y ζi.
    rewrite proph_loan_unfold. iDestruct "Loan" as (wζ0) "[ζVo ζPc]".
    iDestruct (uniq_proph_tok with "ζVo ζPc") as "(ζVo & ζtok & ToζPc)".
    iDestruct (cumulative_time_receipt_mono (1 + (mh + S (pctx_vne K))) with "⧗") as "⧗";
      [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗u ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗k ⧗e]".
    iMod ("Cl" $! (UniqBlocked ty α) (inl (PlaceGhost y ζi)) dh gh D [ζ] 1%Qp
      (∃ idx1, proph_bor_tok ζ (uniq_cell y dh gh γζ) idx1 ∗
        proph_idx_bor_gen α ζ idx1 (uniq_gbody α ty (syn_pmeta y) tid lK))%I
      None (λ π, bt_leaf (PlaceGhostB y ζi π)) with "[//] [//] [//] [%] [%] [//] [//] [%] [%] [%] [] [] ⧖ G' P [ζtok] [ζVo ToζPc Ghζ' Pt1 Gho1 £c ⧗k]")
      as "(Own & H1 & Bor1)".
    { intros ζl _. rewrite prfn_rsv_inl. apply place_ghost_rsv_elem. set_solver. }
    { solve_pmeta. }
    { simpl in *. lia. }
    { split; [|by left].
      split; [left; apply hole_kcond_proph; [done|intros π; by rewrite Htπ /= Hb length_place_ghostb_v Hfl Hsz]|apply hole_rpin_leaf]. }
    { intros Hx. by rewrite (pctx_ltail_xseen K Ht) in Hx. }
    { iDestruct (proph_constr_obs with "Cζ") as "Oζ".
      iApply (proph_obs_impl with "Oζ")=> π Hπ. rewrite !prfn_den_inl /= sem_pmeta_vπ.
      exact (proj1 Hπ). }
    { iRight. iApply pat_mix_of_ok. by iApply (pat_ok_blft with "Inclα"); [apply pctx_no_shr_holds|]. }
    { by rewrite big_sepL_singleton. }
    { iIntros "ζtok". rewrite big_sepL_singleton.
      iDestruct ("ToζPc" with "ζtok") as "ζPc".
      iMod (proph_loan_borrow_gen_pc ⊤ α ζ (uniq_cell y dh gh γζ)
        (uniq_cellπ y fbs dh gh γζ) (uniq_gbody α ty (syn_pmeta y) tid lK)
        with "LFT UNIQ [] [ζVo ζPc] [Ghζ' Pt1 Gho1]") as (idx1) "(Tok1 & #Bor1 & Back1)";
        [solve_ndisj|iApply proph_obs_true=> π; by apply pc_cstr_cellπ
        |by rewrite proph_loan_unfold; iFrame| |].
      { iApply (uniq_gbody_triv_close _ _ _ _ _ _ fbs with "Ghζ'"); [by intros|by intros|].
        iApply uniq_payload_at_intro_later. iNext. iFrame "Gho1 Pt1".
        iApply (persistent_time_receipt_mono with "⧖"). lia. }
      iModIntro. iSplitR "Tok1"; [|iExists idx1; by iFrame "Tok1 Bor1"].
      rewrite /= /bleaf /=. iExists (PlaceGhostB y ζi). iSplitR; [done|].
      iSplitR; [by iApply (uniq_constr_brelb with "Cζ")|].
      iSplitR; [iPureIntro; apply place_ghost_bdep|].
      iSplitR; [iPureIntro; intros π; by rewrite length_place_ghostb_v|].
      iSplitR; [iPureIntro; apply place_ghost_bpin|].
      iSplitR. { iDestruct (proph_constr_obs with "Cζ") as "Oζ".
        iApply (proph_obs_impl with "Oζ")=> π [Hπ _]. exact Hπ. }
      iIntros "#†α".
      iMod (fupd_mask_mono with "(Back1 †α)") as "Lender"; [rewrite /lazyB; solve_ndisj|].
      iMod (lc_fupd_elim_later with "£c Lender") as (c wπc) "[Pc Body]".
      iDestruct (proph_ctrl_cstr_agree with "Cζ Pc") as "(Pc & %Eqc & _)".
      apply pc_cstr_inj in Eqc.
      iMod (uniq_lender_unblock with "LFT PROPH †α [Pc Body]") as (fv fbs') "[B Upd]".
      { iExists c, wπc. by iFrame. }
      iModIntro. iExists fv, fbs'. iFrame "B".
      iApply (guarded_upd_mono with "[⧗k] Upd").
      iIntros "(%x & %d1 & %g1 & %Hx & Eqz & #⧖1 & Gho)".
      iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖1") as "#⧖1'";
        [rewrite /lazyE; solve_ndisj|].
      iModIntro. iExists d1, g1.
      iSplit; [iApply (persistent_time_receipt_mono with "⧖1'"); lia|].
      iExists x. by iFrame "Eqz Gho". }
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iDestruct "Bor1" as (idx1) "[Tok1 #Bor1]".
    iModIntro. iSplit; [done|]. iFrame "L". iExists (lK, y, ζi, dh, gh, idx1). iSplit; [done|].
    iSplitL "Tok1 Ghζ ⧗u".
    { iExists _. iSplitR.
      { iPureIntro. split; [done|]. rewrite -ty_val_eq. apply syn_val_uniq_bor_gen. split; [done|].
        have := ptr_val_vvalid ty lK y Hv. rewrite /ptr_val.
        destruct (decide (ptr_valid lK)); [|done].
        destruct (syn_pmeta y); [done|..]; destruct (decide _); naive_solver. }
      iFrame "⧖".
      iSplit; [iApply "Incl"|]. iSplit; [done|]. iSplit; [done|].
      iSplit; [iPureIntro; lia|]. iExists α, γζ. iFrame "∗#". iApply guards_refl. }
    iApply (vplace_at_close K (UniqBlocked ty α) with "⧖ [⧗p ⧗e]"); [by apply (lty_wf_plug_leaf K (OfTy ty))|..].
    { iDestruct (cumulative_time_receipt_sep with "[$⧗p $⧗e]") as "⧗".
      iApply (cumulative_time_receipt_mono with "⧗"). rewrite !lty_vnrc_plug /= ?lty_num_receipts_plug /=. lia. }
    rewrite pctx_vrfn_blk_cons /= /blk_rfn /= decide_True; [|done]. iExact "Own".
  Qed.

  (** The mutable borrow of a leaf that is sized, or the whole referent of the innermost unique
      borrow and of a type whose values are at the size of their MiniRust type ([pctx_uniq_bor_ok]):
      the program is the pointer to the hole ([pctx_vptr]: its address for a sized leaf,
      [pctx_vptr_sized]; fat for a type with a length). *)
  (** The borrow is of a sized leaf, of the whole referent of the innermost unique borrow, or
      of a leaf of a type with a length on a tail path below the last pointer step
      ([pctx_ltail]: the whole pointee of a box, the root one or a nested one, and the tails of
      structs below it, and the nonempty tail paths below a unique borrow), and the unions of
      the path have no valid sibling of the hole's field ([pctx_uexcl]) (a boolean, decided by
      computation). *)
  Definition pctx_uniq_bor_ok {𝔅 𝔄} (K: pctx 𝔅 𝔄) : bool :=
    (syn_sized 𝔅 || (if pctx_uend K is Some _ then true else false) ||
    (if syn_kind 𝔅 is MKThin then false else true) && pctx_ltail K) && pctx_uexcl K.

  Lemma pctx_uniq_bor_ok_uexcl {𝔅 𝔄} (K: pctx 𝔅 𝔄) : pctx_uniq_bor_ok K → PctxUExcl K.
  Proof. rewrite /pctx_uniq_bor_ok /PctxUExcl. by intros [_ ?]%andb_True. Qed.

  Lemma pctx_uniq_bor_ok_spec {𝔅 𝔄} (K: pctx 𝔅 𝔄) :
    pctx_uniq_bor_ok K → syn_sized 𝔅 ∨ is_Some (pctx_uend K) ∨
      syn_kind 𝔅 ≠ MKThin ∧ pctx_ltail K = true.
  Proof.
    rewrite /pctx_uniq_bor_ok. destruct (syn_sized 𝔅); [by left|right].
    destruct (pctx_uend K), (syn_kind 𝔅), (pctx_ltail K), (pctx_uexcl K); naive_solver.
  Qed.

  (** The holes of [pctx_uniq_bor_ok] are not whole parts of slice places. *)
  Local Lemma sstep_of_uend_gen {𝔅 ℭ} (K: pctx 𝔅 ℭ) κ :
    pctx_uend K = Some κ →
    match ℭ return pctx 𝔅 ℭ → Prop with sliceₛ _ => λ K, pctx_sstep K | _ => λ _, True end K.
  Proof.
    induction K; simpl; try done. intros Hu. specialize (IHK Hu). destruct 𝔄; simpl in *; done.
  Qed.

  Lemma pctx_hnsl_uend {𝔅 𝔄} (K: pctx 𝔅 𝔄) κ : pctx_uend K = Some κ → pctx_hnsl K.
  Proof.
    induction K; simpl; try done; try (intros Hu; by apply IHK);
      try (intros Hu; split; [exact (sstep_of_uend_gen K κ Hu)|by apply IHK]).
    destruct K; [done|..]; intros Hu; by apply IHK.
  Qed.

  Lemma pctx_hnsl_fat {𝔅 𝔄} (K: pctx 𝔅 𝔄) b : pctx_fat K b = true → pctx_hnsl K.
  Proof. induction K; simpl; try done. intros [_ ?]%andb_prop. by apply IHK. Qed.

  (** The pointer to a hole of [pctx_uniq_bor_ok]. *)
  Lemma pctx_beval_vptr {𝔅 𝔄} (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} p (t: bool) :
    pctx_uniq_bor_ok K → pctx_beval K p t true (pe_eval t true (pctx_place K (PEVal p))).
  Proof.
    intros Hok%pctx_uniq_bor_ok_spec. destruct (syn_sized 𝔅) eqn:Hs.
    { have Hsz: Sized 𝔅 by rewrite /Sized Hs.
      iIntros (E n G x bss HE Hmok Hp) "G P". iApply (wp_wand with "[G P]").
      { iApply (wp_pctx_vbptrs_prog E K n G x bss p True%I t true HE Hmok with "[G] P").
        iApply wp_wand; [by iApply wp_eval_path|]. iIntros (?) "->". by iFrame. }
      iIntros (w) "(-> & _ & $ & $)". by rewrite (syn_pmeta_sized _ sized) pe_tres_thin. }
    apply (pctx_beval_vb K p t true). intros _.
    destruct Hok as [Hok|[[κ Hu]|[_ Ht]]]; [done|by eapply pctx_uend_ptail|by apply pctx_ltail_ptail].
  Qed.

  (** The borrow, by the shape of [K] (the conditions of [type_borrow_place_instr]). *)
  Lemma borrow_place_wp {𝔅 𝔄} E L p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      α (ty: type 𝔅) t b e P :
    pctx_uniq_bor_ok K →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
    pctx_bevalP K p t b e (lty_size (OfTy ty)) P → borrow_wp E L p K α ty t b e P.
  Proof.
    intros Hok Out Incl Alv Hev. have ? := pctx_uniq_bor_ok_uexcl K Hok.
    apply pctx_uniq_bor_ok_spec in Hok. move: Alv. rewrite /pctx_balv.
    destruct (pctx_uend K) as [κ|] eqn:Hu; intros Alv.
    { by apply (borrow_wp_uniq _ _ _ α κ K). }
    have Alv': lctx_lft_alive E L (pctx_lft K).
    { eapply lctx_lft_alive_incl; [done|]. apply lctx_lft_incl_intersect_l, lctx_lft_incl_refl. }
    destruct (syn_sized 𝔅) eqn:Hs.
    - have ?: Sized 𝔅 by rewrite /Sized Hs. by apply (borrow_wp_owned _ _ _ α K).
    - destruct Hok as [Hok|[[κ ?]|[Hk Ht]]]; [done|done|].
      by apply (borrow_wp_fat E L p K α ty).
  Qed.

  (** The typed instruction of a borrow: its packages from the two steps of [&ᵘ]. *)
  Lemma type_borrow_of_wp {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxVRoot K} α (ty: type 𝔅) e :
    (∀ v, eval_path p = Some v → lty_wf (pctx_plug K (OfTy ty)) → Closed [] e) →
    borrow_wp E L p K α ty false true e (λ _, True) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ e)
      (λ w, +[w ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hc Hb tid post mask iκs [[x₀ ζm] []].
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L I [P _] Obs".
    iDestruct (tctx_elt_vplace_at with "P") as (v D Hp) "P".
    iAssert ⌜lty_wf (pctx_plug K (OfTy ty))⌝%I as %Hwf. { by iDestruct "P" as "($ & _)". }
    have ? := Hc v Hp Hwf.
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    rewrite /borrow_uniq. wp_bind (Seq Skip Skip). wp_bind Skip.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗1".
    wp_let. wp_let.
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖"); [solve_ndisj|]. iIntros "⧗2".
    wp_let. wp_let.
    iDestruct (cumulative_time_receipt_sep with "[$⧗1 $⧗2]") as "⧗".
    rewrite (_: S (S D) + S (S D) = 2 * S (S D)); [|lia].
    iApply (wp_wand with "[L ⧗ P]"); [by iApply (Hb tid x₀ ζm D v Logic.I Hp with "LFT LCNT TIME PROPH UNIQ E L ⧗ P")|].
    iIntros (w) "(-> & L & %m1 & %Hm1 & V & P)".
    iExists -[m1; (x₀, (pctx_vpath K, uniq_bor_ξi m1) :: ζm)]. iFrame "L I".
    iSplitR "Obs".
    - iSplitL "V".
      { by iApply val_at_tctx_elt. }
      iSplit; [|done]. iApply tctx_elt_vplace_at. iExists v, D. by iFrame.
    - iApply (proph_obs_impl with "Obs")=> π Hπ. by apply Hπ.
  Qed.

  Lemma type_borrow_place_instr {𝔅 𝔄} E L I p (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K}
      α (ty: type 𝔅) :
    pctx_uniq_bor_ok K →
    elctx_sat E L (ty_outlives_E ty α) → lctx_lft_incl E L α (pctx_blft K) →
    lctx_lft_alive E L (pctx_lft K ⊓ pctx_balv K α) →
    typed_instr E L I +[p ◁ₗ pctx_plug K (OfTy ty)] (&ᵘ (pctx_vptr K p))
      (λ w, +[w ◁ᵥ &uniq{α} ty; p ◁ₗ pctx_plug K (UniqBlocked ty α)])
      (λ post '-[x], λ mask π, ∀ m1: ~~ (uniq_borₛ 𝔅),
        uniq_bor_current m1 = pctx_get K x.1 →
        post -[m1; (x.1, (pctx_vpath K, uniq_bor_ξi m1) :: x.2)] mask π).
  Proof.
    intros Hok Out Incl Alv. apply (type_borrow_of_wp E L I p K α ty).
    - intros v Hp Hwf. apply pctx_vptr_closed; [exact (pctx_pclosed_of_wf _ _ Hwf)|by eapply eval_path_closed].
    - apply (borrow_place_wp E L p K α ty); [done..|]. apply pctx_bevalP_of. by apply (pctx_beval_vptr K p false).
  Qed.

  (** Unblocking the whole referent of the innermost borrow, once [α] has ended: the
      enclosing borrows are opened, the blocked body is folded back
      ([uniq_blocked_uniq_unblock]), and the final value of the reborrow is observed by sharing
      the contents of the body. *)
  Lemma unblock_tctx_vplace_uniq {𝔅 𝔄 𝔄l 𝔄l'} p α κ (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    pctx_uend K = Some κ →
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (UniqBlocked ty α) +:: T)
      (p ◁ₗ pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'),
        x'.1 = pctx_set K x.1 (pctx_get K x'.1) ∧ x'.2 = x.2 ∧
        vπ (pctx_get K x'.1) π = vplace_blk_fin K x π ∧ f π xl xl').
  Proof.
    iIntros (Hu Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    have Hκ := pctx_uend_ulfts K κ Hu. have Hne0 := pctx_uend_ulfts_ne K κ Hu.
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    rewrite (lty_vnrc_plug K (UniqBlocked ty α)) /=.
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    have Hhn: pctx_hmode K 0 + pctx_vne K ≤ pctx_dlev K by apply pctx_vhmode_ne_le.
    have Hhn': pctx_dlev K ≤ pctx_hmode K 0 + pctx_vne K + 1 by apply pctx_vhmode_ne_ge.
    rewrite (pctx_hmode_uend K κ) // in Hhn Hhn'.
    have Hne1: 1 ≤ pctx_vne K.
    { destruct (pctx_vne K) eqn:Hz; [|lia]. by apply pctx_vne_ulfts in Hz. }
    set ne := pctx_vne K.
    iDestruct (cumulative_time_receipt_mono (1 + (1 + (ne - 1))) with "⧗") as "⧗"; [lia|].
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗a ⧗]".
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗b ⧗e]".
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "GhT Lα"). }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Hκ".
    { iApply (guards_transitive with "Hu"). by iApply pctx_lft_uend. }
    (* The credits for the access. *)
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗a ⧖0") as "[_ £a]";
      [solve_ndisj|].
    iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£a") as "[£a £u]";
      [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
    iMod (vroot_bacc_gen K (UniqBlocked ty α) with "LFT PROPH UNIQ Hu H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & Hb & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|by rewrite prfn_pmeta_ublk|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
    { iApply (guards_transitive with "Hu"). by iApply (pctx_lft_uincl_fold K _ (UniqBlocked ty α) with "UI"). }
    iEval (rewrite (pctx_kind_uniq K κ) //) in "Hb". iEval (rewrite /hole_bown) in "Hb".
    iEval (rewrite ltype_own_gcp_uniq) in "Hb".
    iEval (rewrite /pctx_vbcloser_gen (pctx_kind_uniq K κ) //) in "Cl". iEval (rewrite /hole_bown) in "Cl".
    set y := pctx_get K x₀.
    (* Unblock: fire the inheritance and settle the restored borrow. *)
    iDestruct (uniq_blocked_uniq_unblock with "LFT PROPH UNIQ Hκ Hty †α H2 £u Hb") as "Upd1".
    iMod (fupd_mask_mono with "Upd1")
      as "(H2 & %y1 & %d1 & %g1 & %idx1 & Eqz & %Hpm1 & #⧖1 & Body)"; [rewrite /lazyE; solve_ndisj|].
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗b ⧖1") as "[#⧖1' £]";
      [solve_ndisj|].
    iDestruct (lc_weaken (1 + (1 + (d1 + d1*(g1+2) + (0 + (d1+1)*(g1+1)) + 1 + 1)))
      with "£") as "[£e [£p £]]"; [rewrite /advance_credits; nia|].
    iMod (lc_fupd_elim_later with "£e Eqz") as "Eqz".
    (* Observe the final value of the reborrow, by sharing the contents. *)
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ2) (fractional.half γ2)
      with "H2 []") as (γ3) "[A [B [#Gh3 #Back3]]]"; [solve_ndisj|iApply guards_refl|].
    iDestruct (guards_transitive with "Gh3 Hκ") as "#Aκ".
    iDestruct (guards_transitive with "Gh3 Hty") as "#Bty".
    iMod (uniq_body_acc with "LFT UNIQ Aκ Body A") as "(Pl & ⧗1 & CloseB)"; [solve_ndisj|].
    iMod (lc_fupd_elim_later with "£p Pl") as "Pl".
    iMod (uniq_payload_run with "Bty B Pl") as "(B & #⧖p & Gho & Pt)"; [solve_ndisj|].
    iMod (proph_eqz_obs_by_share ty with "LFT Bty B £ Eqz Gho") as "(#Obs1 & B & Gho)".
    iSpecialize ("CloseB" $! y1 d1 g1 with "[//] [Pt Gho] ⧗1"). { iNext. iFrame "⧖p Gho Pt". }
    iMod (fupd_mask_mono with "CloseB") as "[Body A]"; [solve_ndisj|].
    iMod (fupd_mask_mono with "(Back3 A B)") as "H2"; [solve_ndisj|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗e ⧖1'") as "#⧖2"; [solve_ndisj|].
    (* Close the place at the unblocked state, at the maximal depths. *)
    set Dn := D `max` (ne - 1 + S (S d1 `max` g1)).
    iCombine "⧖0 ⧖2" as "⧖D".
    iMod ("Cl" $! (OfTy ty) (inl (PlaceIn y1)) d1 g1 Dn [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [] [] [] G' P [] [Body]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { rewrite !prfn_pmeta_inl /=. apply Hpm1. }
    { apply lty_rok_in. }
    { rewrite /Dn. lia. }
    { done. }
    { intros Hx. by rewrite (proj2 (pctx_uend_xseen K κ Hu)) in Hx. }
    { iApply (proph_obs_impl with "Obs1")=> π Hπ. rewrite !prfn_den_inl /=. by rewrite Hπ. }
    { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. rewrite ltype_own_gcp_uniq. iExists y1, idx1. iFrame. iPureIntro. split; [done|]. split; [done|apply Hpm1]. }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((pctx_set K x₀ y1, ζm) -:: xl').
    iSplitR; [done|].
    iMod "ToT'". iModIntro. iNext. iMod "ToT'". iModIntro.
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iSplitR "Obs'".
    { iFrame "T'". iExists _. iSplit; [done|].
      iApply (vplace_own_close K _ _ _ Dn with "[] [⧗r]"); [by apply (lty_wf_plug_leaf K (UniqBlocked ty α))|..].
      { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
      { rewrite (lty_vnrc_plug K (OfTy ty)) /=. iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
      by rewrite pctx_get_set // pctx_vrfn_set. }
    iCombine "Obs1 Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Heq Hf].
    split; [by rewrite /= pctx_get_set //|]. split; [done|]. split; [|done].
    rewrite /vplace_blk_fin /= pctx_get_set; [|done]. change (pctx_get K x₀) with y.
    symmetry. exact Heq.
  Qed.

  (** * Unblocking a shared leaf below unique borrows *)

  (** Unblocking a shared leaf below unique borrows, once [α] has ended (as
      [unblock_tctx_oplace_shr]): the value and the depths do not change; the receipt of
      the leaf (if it is below a unique borrow) pays for opening the enclosing borrows. *)
  (** Unblocking a shared-blocked leaf in [Owned] mode, for the hole of an access at its byte
      tree: the bytes are kept. (In [Uniq] mode, [shr_blocked_uniq_unblock].) *)
  Lemma unblock_shr_blocked_bkind {iv: bool} bk v m {𝔄} (ty: type 𝔄) α r tπ d g tid l :
    [†α] -∗ hole_bown bk false v iv (ShrBlocked (OfTy ty) α) (Owned m) (lty_pat (ShrBlocked (OfTy ty) α)) r tπ d g tid l
      ={lazyE}=∗ hole_bown bk false v iv (OfTy ty) (Owned m) (lty_pat (OfTy ty)) r tπ d g tid l.
  Proof.
    iIntros "Dead (%bπ & %Ht & H)". destruct r as [lr|]; [|by destruct v].
    destruct v; cbn.
    - iDestruct "H" as (x fbs) "(Rel & % & %Hb & _ & _ & _ & Inh)".
      iMod (fupd_mask_mono with "(Inh Dead)") as "O"; [apply lazyB_lazyE|]. iModIntro.
      iExists bπ. iSplit; [done|]. iExists x, fbs. by iFrame.
    - iDestruct "H" as (x fbs) "(Rel & %Hb & _ & _ & _ & Inh)".
      iMod (fupd_mask_mono with "(Inh Dead)") as "O"; [apply lazyB_lazyE|]. iModIntro.
      iExists bπ. iSplit; [done|]. iExists x, fbs. by iFrame.
  Qed.

  Lemma unblock_tctx_vplace_shr_deep_ofty {𝔅 𝔄 𝔄l 𝔄l'} p α (K: pctx 𝔅 𝔄) `{!PctxNoShr K} `{!PctxVRoot K} (ty: type 𝔅)
      (T: tctx 𝔄l) (T': tctx 𝔄l') E L f :
    lctx_lft_alive E L (pctx_lft K) → unblock_tctx E L α T T' f →
    unblock_tctx E L α (p ◁ₗ pctx_plug K (ShrBlocked (OfTy ty) (α)) +:: T)
      (p ◁ₗ pctx_plug K (OfTy ty) +:: T')
      (λ π '(x -:: xl), λ '(x' -:: xl'), x' = x ∧ f π xl xl').
  Proof. 
    iIntros (Alv Un G tid [x xl] ?) "#LFT #LCNT #TIME #PROPH #UNIQ #E #L G #†α /=[(%v & %Hp & Own) T]".
    destruct x as [x₀ ζm].
    iEval (rewrite vplace_own_open) in "Own". iDestruct "Own" as (Hwf D) "(#⧖0 & ⧗ & Own)".
    have Hdl: 1 ≤ pctx_dlev K by apply pctx_vroot_dlev.
    rewrite (lty_vnrc_plug K (ShrBlocked (OfTy ty) α)) /=.
    iDestruct (cumulative_time_receipt_sep with "⧗") as "[⧗r ⧗]".
    leaf_open "L" with "G" as "[L1 back]"; [set_solver|].
    iDestruct (Alv with "LCNT L1 E") as "#Lα". iMod ("back" with "L1") as "G".
    (* Half of [G] for the rest of the context, the other half for the place. *)
    iMod (fractional.frac_split_guard_in_half with "G L") as (γ1) "[GT [GP [#GhT #BackT]]]";
      [solve_ndisj|].
    iMod (Un with "LFT LCNT TIME PROPH UNIQ E GhT GT †α T") as (dT xl') "[#⧖T ToT']".
    iAssert (fractional.half γ1 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu".
    { iApply (guards_transitive with "GhT Lα"). }
    (* The credits for the access: none below no unique borrow, otherwise from the receipt
       (with one more, for the unblock of a whole referent). *)
    iAssert (|={⊤}=> £(pctx_vacc_cred K D) ∗ (⌜pctx_vne K = 0⌝ ∨ £1))%I with "[⧗]" as ">[£a £u]".
    { destruct (pctx_vne K) as [|ne'] eqn:Hne.
      - rewrite /pctx_vacc_cred (pctx_vne_ulfts K Hne). iSplitR; [iApply lc_zero|by iLeft].
      - iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗ ⧖0") as "[_ £]";
          [solve_ndisj|].
        iDestruct (lc_weaken (pctx_vacc_cred K D + 1) with "£") as "[$ £]";
          [have := pctx_vacc_cred_le K D; rewrite /advance_credits; nia|].
        iModIntro. by iRight. }
    (* Half of the guard for the access, the other half for the unblock. *)
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γ1) (fractional.half γ1)
      with "GP []") as (γ2) "[H1 [H2 [#Gh2 #Back2]]]"; [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft K])%I as "#Hu2".
    { iApply (guards_transitive with "Gh2 Hu"). }
    iMod (vroot_bacc_gen K (ShrBlocked (OfTy ty) α) with "LFT PROPH UNIQ Hu2 H1 £a Own")
      as (G' dh gh tπh bkh bss) "(% & G' & #G'G & -> & %Hdh & %Hagr & _ & Hb & P & #UI & Cl)"; [solve_hnsl|done|solve_ndisj|solve_pmeta|solve_lshape|].
    destruct Hdh as (Hdh & Hgh & Hin).
    iEval (rewrite /pctx_vbcloser_gen) in "Cl".
    iAssert (|={⊤}=> fractional.half γ2 ∗ hole_bown bkh false (pctx_vfat K) (pctx_hinv K false) (OfTy ty)
      (pctx_kind K (Owned 0) x₀) (lty_pat (OfTy ty)) (inl (PlaceIn (pctx_get K x₀))) tπh dh gh tid
      (pctx_vloc K (lty_size (ShrBlocked (OfTy ty) α)) x₀))%I with "[H2 Hb £u]" as ">[H2 Hb]".
    { destruct (pctx_uend K) as [κ|] eqn:Hue.
      - (* The whole referent of a unique borrow: its body is folded back. *)
        rewrite (pctx_kind_uniq K κ) // /hole_bown !ltype_own_gcp_uniq !ltype_own_uniq_iv /=.
        iDestruct "£u" as "[%Hne|£u]".
        { exfalso. by apply (pctx_uend_ulfts_ne K κ), pctx_vne_ulfts. }
        iAssert (fractional.half γ2 &&{↑NllftG}&&> @[κ])%I as "#Hκ".
        { iApply (guards_transitive with "Hu2"). by iApply pctx_lft_uend. }
        iAssert (fractional.half γ2 &&{↑NllftG}&&> @[ty_lft ty])%I as "#Hty".
        { iApply (guards_transitive with "Hu2").
          by iApply (pctx_lft_uincl_fold K _ (ShrBlocked (OfTy ty) α) with "UI"). }
        iDestruct (shr_blocked_uniq_unblock κ (pctx_hξi K x₀) ty α (PlaceIn (pctx_get K x₀)) dh gh tid
          (pctx_vloc K (lty_size (ShrBlocked (OfTy ty) α)) x₀) with "LFT PROPH UNIQ Hκ Hty †α H2 £u Hb")
          as "Upd".
        iMod (fupd_mask_mono with "Upd") as "[$ Hb]"; [rewrite /lazyE; solve_ndisj|].
        iModIntro. iExact "Hb".
      - rewrite (pctx_kind_owned K 0) //. iFrame "H2".
        iDestruct (unblock_shr_blocked_bkind bkh (pctx_vfat K) (pctx_hmode K 0) ty α with "[] Hb")
          as "Hb"; [iExact "†α"|].
        iMod (fupd_mask_mono with "Hb") as "Hb"; [rewrite /lazyE; solve_ndisj|]. done. }
    iMod ("Cl" $! (OfTy ty) (inl (PlaceIn (pctx_get K x₀))) dh gh D [] 1%Qp True%I None tπh
      with "[//] [//] [//] [%] [%] [%] [//] [%] [%] [%] [//] [] ⧖0 G' P [] [Hb]") as "(Own & H1 & _)".
    { intros ??. apply prfn_rsv_in. }
    { solve_pmeta. }
    { apply lty_rok_in. }
    { lia. }
    { apply hole_ok_same. }
    { by intros _. }
    { iRight. iApply pat_mix_of_ok. iApply pat_ok_ulfts_leaf. }
    { done. }
    { iIntros "_ !>". iSplit; [|done]. iExact "Hb". }
    iMod (fupd_mask_mono with "(Back2 H1 H2)") as "GP"; [solve_ndisj|].
    iModIntro. iExists dT, ((x₀, ζm) -:: xl'). iSplitR; [done|].
    iApply (step_fupd_wand with "ToT'"). iIntros "ToT'".
    iApply (step_fupdN_wand with "ToT'"). iIntros ">(GT & T' & #Obs')".
    iMod (fupd_mask_mono with "(BackT GT GP)") as "$"; [solve_ndisj|].
    iModIntro. iFrame "T'". iSplitR "Obs'".
    { iExists _. iSplit; [done|]. iApply (vplace_own_close with "⧖0 [⧗r]"); [by apply (lty_wf_plug_leaf K (ShrBlocked (OfTy ty) α))| |done].
      rewrite (lty_vnrc_plug K (OfTy ty)) /=. iApply (cumulative_time_receipt_mono with "⧗r"). lia. }
    iApply (proph_obs_impl with "Obs'")=> π Hf. by split.
  Qed.

End puniq.

(** [lty_blk_ok] of a new place type with no blocked lifetimes. *)
Global Hint Extern 0 (lty_blk_ok _ _ _ _ _) => apply lty_blk_ok_nil; done : core.
Global Hint Extern 0 (lty_blk_ok _ _ _ _ _) => apply lty_blk_ok_nil; done : lrust_typing.
