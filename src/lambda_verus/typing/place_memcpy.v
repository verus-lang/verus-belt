(** * Byte copies between places

  A byte copy [pctx_vexpr Kd pd <-ᵇ{n} pctx_vexpr Ks ps] ([memcpy], a [MemCopy] of [n]
  bytes) copies the bytes of the leaf at the hole of the source place
  [ps ◁ₗ pctx_plug Ks …] into the place [ltd] at the hole of the destination place
  [pd ◁ₗ pctx_plug Kd ltd]. It is byte-preserving (no decode/encode; a round trip through a
  value is a typed [Load] and a typed [Store]); the value of the copied bytes passes the
  check of the type ([bytes_check], from the law [ty_check] of the type, whose lifetimes are
  alive). Two rules, by the source:

  - [type_memcpy_copy_place_instr]: the source is any place readable as in
    [type_read_place_instr] ([place_read.v]: a [Copy] leaf, [pctx_rleaf], below any mix of
    fields, sums, owned pointers, unique borrows, shared references and resolved unique
    borrows); it does not change; the access to it is [wp_vplace_racc].
  - [type_memcpy_move_place_instr]: the source is any leaf [OfTy ty] at a position it can be
    moved out of ([PctxMovable]: an owned path, or the contents of an opened node below
    unique borrows), as in [type_move_place_instr] ([place_own.v]); its value may contain
    cells, which are moved with the bytes; it becomes moved-out ([Moved ty]). The access to
    it is [wp_vplace_macc].

  The two differ in what happens to the source (a shared or owned read of a [Copy] value,
  which stays, against the transfer of the fancy bytes of any value, with its cells); a
  common statement would need a computed source type and transformer, for no gain.

  The destination is any place writable as in [type_write_place_instr] ([place_write.v]),
  with the new type [ty] of the source ([pctx_wty]: any place that owns its bytes, of the
  folded type [ty], or, along an owned path without sums, of any type of the same layout,
  e.g. a box [↯ n] gets the type of the copied value); the old value of an [OfTy] leaf is
  resolved ([lty_wres]), and its access is [wp_vplace_wacc].

  The first step (of the address of the destination) gives the credits for the access to
  the destination and the resolution, and the cumulative time receipts to raise its depths;
  the first step of the address of the source those for the access to the source. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export type ltype lpath pctx_acc vplace place_own place_write place_read.
From lrust.typing Require Import type_context programs lft_contexts uniq_util uniq_bor own shr_bor bytes_layout value_ctx unit uninit freeable_util place_puniq gmb_cells.
From lrust.lifetime Require Import lifetime_full.
From guarding Require Import guard tactics.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section memcopy_frz.
  Context `{!typeG Σ}.

  (** The deep opening of exact contents ([gcont_open]): the fancy bytes [fbs] are the
      canonical labels of [fv] with the opened plain bytes ([frepr_canon]). *)
  Lemma gcont_c_open E l m fv fbs :
    lazyE ∪ ↑gcellsN ⊆ E → mty_wf m →
    gcells_ctx -∗ £ 1 -∗ gcont_c m l fv fbs ={E}=∗
      ∃ bs v, l ↦b bs ∗
        ⌜decode_value m bs = Some v ∧ fbs = fb_mix (fv_fbytes m fv) bs ∧ fv_agree m fv v⌝ ∗
        gtransit m fv v.
  Proof.
    iIntros (HE Hwf) "#GC Lc C".
    iDestruct "C" as (R) "(Hfb & [%Hrep %HR] & Hc)".
    destruct (decide (fv_cells fv = [])) as [Hnc|Hc].
    { destruct (fv_nocells_lift _ _ _ _ Hrep Hnc) as [w0 ->].
      destruct (frepr_lift _ _ _ _ Hrep) as (bs & -> & Hd).
      rewrite gfbytes_bytes. iModIntro. iExists bs, w0. iFrame "Hfb". iSplit.
      - iPureIntro. split_and!; [done| |apply fv_agree_refl]. rewrite fv_fbytes_lift fb_mix_plain //.
        by rewrite length_encode_value (decode_value_length _ _ _ Hd).
      - iApply gtransit_lift. by eapply decode_value_wf. }
    iDestruct "GC" as "[GCi _]".
    iInv "GCi" as (Reg) "[>Auth Ctx]" "Hcl".
    iMod (lc_fupd_elim_later with "Lc Ctx") as "#Ctx".
    iMod (fupd_mask_subseteq lazyE) as "Hclm".
    { have := lazyE_gcellsN. set_solver. }
    iMod (gopen_rec Reg (size Reg) R m fbs fv HR Hrep [] l Hwf with "Ctx Auth [] Hfb Hc")
      as (bs v) "(Auth & _ & Hbs & %Hd & %Hag & Cl)".
    { constructor. } { by intros ? ?%elem_of_nil. } { simpl. lia. } { by rewrite /gtoks. }
    iMod "Hclm" as "_". iMod ("Hcl" with "[Auth]") as "_".
    { iNext. iExists Reg. iFrame "Auth Ctx". }
    iModIntro. iExists bs, v. iFrame "Hbs". iSplit.
    { iPureIntro. split_and!; [done| |by eapply frepr_fv_agree].
      apply (frepr_canon R); [done|done|done| |done].
      rewrite (decode_value_length _ _ _ Hd) (frepr_length _ _ _ _ HR Hrep) //. }
    iSplit.
    { iPureIntro. split; [by eapply decode_value_wf|]. intros w0 ->. by rewrite fv_cells_lift in Hc. }
    iSplit; [iPureIntro; by eapply frepr_nodyn|].
    iIntros (l' bs' Hd') "Hbs'". iMod ("Cl" with "[//] Hbs'") as "(Hfb & Hc & %Hrep')".
    iModIntro. iApply (gcont_c_canon _ _ _ (fb_mix fbs bs')); [done| |by apply fb_mix_lookup_inr|].
    { rewrite fb_mix_length // (decode_value_length _ _ _ Hd') (frepr_length _ _ _ _ HR Hrep) //. }
    iExists R. by iFrame.
  Qed.

  (** A verbatim move of exact contents: the contents at the new location have the same
      fancy bytes. The check of the copied value, which agrees with [fv] ([fv_agree]), is
      given by [Chk]. *)
  Lemma wp_gcont_c_memcopy E l l' m fv fbs bs0 Q :
    lazyE ∪ ↑gcellsN ∪ ↑naN ⊆ E → mty_wf m → loc_aligned l (mty_align m) →
    loc_aligned l' (mty_align m) → length bs0 = mty_size m →
    {{{ gcells_ctx ∗ £ 1 ∗ gcont_c m l fv fbs ∗ ▷ l' ↦b bs0 ∗
        (∀ v, ⌜fv_agree m fv v⌝ -∗ check_upd E m v True Q) }}}
      MemCopy Na1Ord m (MLit $ VPtr l') (MLit $ VPtr l) @ E
    {{{ bs v, RET #☠; l ↦b bs ∗ ⌜decode_value m bs = Some v⌝ ∗ gcont_c m l' fv fbs ∗ Q }}}.
  Proof.
    iIntros (HE Hwf Hal Hal' Hlen Φ) "(#GC & Lc & C & Hl' & Chk) HΦ".
    iMod (gcont_c_open with "GC Lc C") as (bs v) "(Hbs & (%Hd & -> & %Hag) & [_ [_ Tr]])";
      [set_solver|done|].
    iApply wp_fupd.
    iApply (wp_memcopy_chk _ _ _ _ _ _ True%I Q with "[$Hl' $Hbs Chk]");
      [set_solver|done|done|done|by eapply decode_value_length|..].
    { iSplit; [done|]. iApply bytes_check_upd_of; [done|]. by iApply "Chk". }
    iIntros "!> (Hl' & Hbs & Q)".
    iMod (fupd_mask_mono with "(Tr [//] Hl')") as "C"; [set_solver|].
    iModIntro. iApply "HΦ". by iFrame.
  Qed.

  (** A verbatim move of frozen bytes: the bytes at the new location have the same fancy
      bytes. The check of the copied value, which agrees with the fancy value of [x], is
      given by [Chk]. *)
  Lemma wp_bytes_frz_memcopy {𝔄} E (ty: type 𝔄) l l' x fbs bs0 Q :
    lazyE ∪ ↑gcellsN ∪ ↑naN ⊆ E → loc_aligned l' (ty_align ty) → length bs0 = ty_bsize ty →
    {{{ gcells_ctx ∗ £ 1 ∗ bytes_frz ty l x fbs ∗ ▷ l' ↦b bs0 ∗
        (∀ fv v, ⌜ty.(ty_fval) x = Some fv⌝ -∗ ⌜fv_agree (ty_mty ty) fv v⌝ -∗
          check_upd E (ty_mty ty) v True Q) }}}
      MemCopy Na1Ord (ty_mty ty) (MLit $ VPtr l') (MLit $ VPtr l) @ E
    {{{ bs, RET #☠; l ↦b bs ∗ ⌜length bs = ty_bsize ty⌝ ∗ ⌜pb_reads_ok (syn_pbytes 𝔄) bs⌝ ∗
        bytes_frz ty l' x fbs ∗ Q }}}.
  Proof.
    iIntros (HE Hal' Hlen Φ) "(#GC & Lc & (%Hal & %R & %fv & Hfb & %Hf & Hc) & Hl' & Chk) HΦ".
    destruct Hf as ([Hlf (fv' & Hfv' & Hrep)] & HR & Hfv). rewrite Hfv in Hfv'. injection Hfv' as <-.
    iApply (wp_gcont_c_memcopy _ l l' _ fv fbs bs0 Q with "[$GC $Lc Hfb Hc $Hl' Chk]");
      [done|apply ty_mty_wf|done|done|done| |].
    { iSplitL "Hfb Hc"; [iExists R; by iFrame|]. iIntros (v Hag). by iApply "Chk". }
    iIntros "!>" (bs v) "(Hbs & %Hd & (%R' & Hfb & [%Hrep' %HR'] & Hc) & Q)". iApply "HΦ".
    iFrame "Hbs Q".
    iSplit; [iPureIntro; by eapply decode_value_length|].
    iSplit; [iPureIntro; rewrite -ty_mty_eq in Hd; by eapply pb_reads_ok_decode|]. iSplit; [done|]. iExists R', fv. iFrame. iPureIntro. split_and!; [|done|done].
    split; [done|]. by exists fv.
  Qed.

  (** A verbatim move of the frozen bytes of a value without cells at a backend, through the
      guard of the storages ([bkfbytes_guard]; no later, no credit): the plain bytes stay at
      the source. *)
  Lemma wp_bkfrz_memcopy_nocell {𝔄} E bk (ty: type 𝔄) l l' x fbs bs0 Q :
    ↑naN ⊆ E → syn_nocell 𝔄 → loc_aligned l' (ty_align ty) → length bs0 = ty_bsize ty →
    bk_wf bk -∗ bkfrz bk ty l x fbs -∗ ▷ l' ↦b bs0 -∗
    (∀ fv v, ⌜ty.(ty_fval) x = Some fv⌝ -∗ ⌜fv_agree (ty_mty ty) fv v⌝ -∗
      check_upd E (ty_mty ty) v True Q) -∗
    WP MemCopy Na1Ord (ty_mty ty) (MLit $ VPtr l') (MLit $ VPtr l) @ E {{ _, ∃ bs,
      bkmt bk l bs ∗ ⌜length bs = ty_bsize ty⌝ ∗ ⌜pb_reads_ok (syn_pbytes 𝔄) bs⌝ ∗
      bytes_frz ty l' x fbs ∗ Q }}.
  Proof.
    iIntros (HE Hnc Hal' Hlen) "#W B Hl' Chk". rewrite bkfrz_g. iDestruct "B" as "[B G]".
    iDestruct (bytes_frz_g_fval with "G") as %[fv Hfv]. have Hfv0 := Hfv.
    rewrite ty_fval_nocell // in Hfv. apply fmap_Some in Hfv as (w0 & Hw0 & ->).
    rewrite (bytes_frz_g_plain _ _ _ w0) //. iDestruct "G" as %(Hfbs & Hb & Hal).
    set bs := fb_erase <$> fbs. rewrite -/bs in Hfbs Hb.
    have Hd : decode_value (ty_mty ty) bs = Some w0 by eapply ty_bytes_decode.
    have Hlb : length bs = ty_bsize ty by eapply decode_value_length.
    iAssert (bkbytes bk l bs &&{↑naN}&&> l ↦b bs)%I as "#Gd".
    { iPoseProof (bkfbytes_guard (↑naN) bk l (inr <$> bs) with "W") as "G".
      { trans (↑NllftG : coPset); [rewrite /bkN; solve_ndisj|done]. }
      rewrite gfbytes_bytes. iExact "G". }
    iEval (rewrite Hfbs -/(bkbytes bk l bs)) in "B".
    iMod lc_zero as "Lc0".
    iApply (wp_memcopy_guarded_gen_chk E l' l bs0 (ty_mty ty) (bkbytes bk l bs) (l ↦b bs)
      (.= bs) 0 Q with "[$Hl' $Gd $B $Lc0 Chk]");
      [done|exact Hal'|intros ? ->; exact Hal|exact Hlen|intros ? ->; exact Hlb| |].
    { iSplit; [iIntros "!> Pt"; iExists bs; iFrame; iSplit; [done|]; by iIntros "$"|].
      iIntros (bs' ->). iApply bytes_check_upd_of; [exact Hd|].
      iApply ("Chk" with "[//]"). iPureIntro. apply fv_agree_refl. }
    iIntros "!>" (bs') "(-> & Hl' & B & Q)". iExists bs. rewrite bkmt_b. iFrame "B Q".
    iSplit; [done|].
    iSplit; [iPureIntro; rewrite -ty_mty_eq in Hd; by eapply pb_reads_ok_decode|].
    rewrite bytes_frz_g_split Hfbs gfbytes_bytes. iFrame "Hl'".
    rewrite (bytes_frz_g_plain _ _ _ w0) // -Hfbs. done.
  Qed.
End memcopy_frz.

Section memcpy.
  Context `{!typeG Σ}.

  (** Copying the bytes of a readable [Copy] leaf into a writable place; the lifetimes of
      its type are alive. *)
  Lemma type_memcpy_copy_place_instr {𝔅d 𝔄d 𝔅 𝔄 𝔄d'} E L I pd ps (Kd: pctx 𝔅d 𝔄d)
      `{!PctxNoShr Kd} `{!PctxVRoot Kd} (ltd: lty 𝔅d) (Kd': pctx 𝔅 𝔄d') fd Φ
      (Ks: pctx 𝔅 𝔄) `{!PctxVRoot Ks} (lt: lty 𝔅) (ty: type 𝔅) κs :
    pctx_wty Kd ltd ty Kd' fd → lty_wres E L ltd Φ →
    lctx_lft_alive E L (pctx_lft Kd) →
    pctx_rleaf Ks lt ty κs → Copy ty → lctx_lft_alive E L (ty_lft ty) →
    lctx_lft_alive E L (pctx_lft Ks ⊓ κs) →
    typed_instr E L I +[pd ◁ₗ pctx_plug Kd ltd; ps ◁ₗ pctx_plug Ks lt]
      (pctx_vexpr Kd pd <-ᵇ{(ty_mty ty)} pctx_vexpr Ks ps)
      (λ _, +[pd ◁ₗ pctx_plug Kd' (OfTy ty); ps ◁ₗ pctx_plug Ks lt])
      (λ post '-[xd; xs], λ mask π, Φ (pctx_get Kd xd.1) π →
        ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
        post -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π).
  Proof.
    intros Hw Rslv Alvd Hl Hcopy0 Alvt Alvs. assert (NoCell 𝔅) by exact (copy_nocell ty).
    iIntros (tid post mask iκs [xd [xs []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Td & Ts & _) Obs".
    destruct xd as [xd₀ ζd]. destruct xs as [xs₀ ζs]. rewrite /memcpy.
    iDestruct "Td" as (vd Hpd) "Td". iEval (rewrite vplace_own_open) in "Td".
    iDestruct "Td" as (Hwfd Dd) "(#⧖d & ⧗d & Ownd)".
    iDestruct "Ts" as (vs Hps) "Ts". iEval (rewrite vplace_own_open) in "Ts".
    iDestruct "Ts" as (Hwfs Ds) "(#⧖s & ⧗s & Owns)".
    have ? : Sized 𝔅 by apply nocell_sized.
    iDestruct (Alvd with "LCNT L E") as "#Alvd". iDestruct (Alvs with "LCNT L E") as "#Alvs".
    iDestruct (Alvt with "LCNT L E") as "#Alvt".
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iMod (fractional.frac_split_guard_in_half NllftG (fractional.half γh)
      (fractional.half γh) with "H1 []") as (γ2) "[A [B [#Gh2 #Back2]]]";
      [solve_ndisj|iApply guards_refl|].
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft Kd])%I as "#GAd".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "Ghalf").
      iApply (guards_transitive with "Alvd"). iApply guards_refl. }
    iAssert (fractional.half γ2 &&{↑NllftG}&&> @[pctx_lft Ks ⊓ κs])%I as "#GBs".
    { iApply (guards_transitive with "Gh2"). iApply (guards_transitive with "Ghalf Alvs"). }
    iCombine "⧖d ⧖s" as "⧖m". set M := Dd `max` Ds.
    have HM: Dd ≤ M ∧ Ds ≤ M by rewrite /M; lia.
    (* The first step of the address of the destination: credits and cumulative time
       receipts. *)
    wp_bind (place_addr (pctx_vexpr Kd pd)).
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖m"); [solve_ndisj|].
    iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 (S M) with "⧗") as "[⧗c ⧗k]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖m") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken ((3 * Dd + 5) + (1 + (1 + Dd * (Dd + 1))) + 1 + S M) with "£")
      as "[[[£a [£r £s]] £f] £c]"; [rewrite /advance_credits; nia|].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    wp_bind (pctx_vexpr Kd pd).
    iApply (wp_vplace_wacc _ Kd ltd ty Kd' fd with "LFT PROPH UNIQ GAd A £a ⧖d ⧗d Ownd");
      [done|solve_ndisj|done|done|].
    iIntros (ld dh gh [Hdh Hgh]) "Oldd Cld". wp_pure _.
    (* Resolve the old value of the destination; its bytes. *)
    iCombine "£r £s £f" as "£r".
    iDestruct (lc_weaken (1 + (1 + Dd * (Dd + 1)) + 1) with "£r") as "£r"; [lia|].
    iMod (lty_wold_resolve E L ltd Φ _ dh gh Dd with "LFT LCNT PROPH UNIQ TIME E Ghalf H2 GC £r Oldd")
      as "(Obs' & H2 & %bsd & Hbsd & %Hlend & %Hald)"; [done|lia|lia|solve_lazyE|].
    have Hald' : loc_aligned ld (ty_align ty) by rewrite (pctx_wty_align _ _ _ _ _ Hw).
    (* The first step of the address of the source: credits for its access. *)
    wp_bind (place_addr (pctx_vexpr Ks ps)).
    iApply (wp_persistent_time_receipt with "TIME ⧖s"); [solve_ndisj|].
    iIntros "£s _". wp_bind (pctx_vexpr Ks ps).
    iApply (wp_vplace_racc _ Ks lt ty κs with "LFT PROPH UNIQ GBs B £s ⧖s ⧗s Owns");
      [done|solve_ndisj|done|done|].
    rewrite /vplace_rcont.
    iIntros (ls G2 dd dhs ghs ([w Hw'] & ? & ?)) "#Guard G2 £dd #Ghos Cls".
    wp_pure _.
    (* Copy the bytes; their check from the law of [ty]. *)
    iApply wp_fupd.
    iDestruct (bytes_grd_view with "Guard") as (bsg) "#Guard'"; [done|].
    iDestruct (lc_weaken (S ghs) with "£c") as "£c"; [lia|].
    iAssert (∀ bs, ⌜ty_bytes ty (pctx_get Ks xs₀) bs ∧ loc_aligned ls (ty_align ty)⌝ -∗
      bytes_check_upd ⊤ (ty_mty ty) bs True
        (fractional.half γh ∗ ty.(ty_gho_own) (pctx_get Ks xs₀) dhs ghs tid))%I
      with "[H2 £c]" as "Chk".
    { iIntros (bs [Hb _]). iApply bytes_check_upd_of; [by eapply ty_bytes_decode|].
      iApply (ty_check_upd_val with "LFT [] H2 £c Ghos"); [solve_ndisj|done|].
      iIntros (_). iApply (guards_transitive with "Ghalf Alvt"). }
    iApply (wp_memcopy_guarded_gen_chk _ ld ls bsd (ty_mty ty) G2
      (ls ↦b bsg ∗ ⌜ty_bytes ty (pctx_get Ks xs₀) bsg ∧ loc_aligned ls (ty_align ty)⌝)
      (λ bs, ty_bytes ty (pctx_get Ks xs₀) bs ∧ loc_aligned ls (ty_align ty)) dd _
      with "[$Hbsd $G2 $£dd $Chk]");
      [solve_ndisj|done|by intros ? [_ ?]|by rewrite Hlend -(pctx_wty_bsize _ _ _ _ _ Hw)|
       intros ? [??]; by eapply ty_bytes_length|..].
    { iFrame "Guard'". iIntros "!> [Hbs %Hb]". iExists bsg. iFrame "Hbs". iSplit; [done|].
      by iIntros "$". }
    iIntros "!>" (bs2) "([%Hbs2 _] & Hbsd & G2 & H2 & _)".
    iMod (fupd_mask_subseteq (⊤ ∖ ↑advN)) as "Hcl"; [solve_ndisj|].
    iMod ("Cls" with "G2") as "[Ts B]". iDestruct (vplace_at_own_intro with "Ts") as "Ts".
    (* Close the destination at the copied value. *)
    iDestruct (cumulative_time_receipt_mono (pctx_dlev Kd) with "⧗k") as "⧗k"; [lia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖s") as "#⧖k"; [solve_ndisj|].
    set Dn := Dd `max` (pctx_dlev Kd + Ds).
    iCombine "⧖d ⧖k" as "⧖D".
    rewrite /vplace_wcloser.
    iDestruct (bytes_own_of_bytes with "Hbsd") as "Hbsd"; [done|done|].
    iEval (rewrite bytes_own_frz) in "Hbsd". iDestruct "Hbsd" as (fb) "Hbsd".
    iEval (rewrite -vbytes_frz_sized) in "Hbsd".
    iDestruct (vbytes_frz_vfbytes_ok with "Hbsd") as %Hfb.
    iEval (rewrite vbytes_frz_sized) in "Hbsd".
    iMod ("Cld" $! (pctx_get Ks xs₀) fb dhs ghs Dn with "[%] [] Hbsd Ghos") as "[Td A]".
    { rewrite /Dn. lia. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    iDestruct (vplace_at_own_intro with "Td") as "Td".
    iMod "Hcl" as "_".
    iMod (fupd_mask_mono with "(Back2 A B)") as "H1"; [solve_ndisj|].
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro. iExists -[(pctx_bset Kd' (fd xd₀ (pctx_get Ks xs₀)) 0 fb, ζd); (xs₀, ζs)].
    iFrame "L I". iSplitR "Obs Obs'".
    { iSplitL "Td"; [iExists _; by iFrame|]. iSplit; [|done]. iExists _. by iFrame. }
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ HΦ].
    by apply Hπ.
  Qed.
  (** Moving the bytes (and the cells) of a leaf at a position it can be moved out of
      ([PctxMovable], as [type_move_place_instr]: an owned path, or the contents of an opened
      node below unique borrows) into a writable place; the source becomes moved-out
      ([Moved ty]). The destination gets the frozen bytes of the source, which the nearest box
      above the source records ([pctx_bget]). The lifetimes of the type of the source are
      alive. *)
  Lemma type_memcpy_move_place_instr {𝔅d 𝔄d 𝔅 𝔄 𝔄d'} `{!Sized 𝔅} E L I pd ps (Kd: pctx 𝔅d 𝔄d)
      `{!PctxNoShr Kd} `{!PctxVRoot Kd} (ltd: lty 𝔅d) (Kd': pctx 𝔅 𝔄d') fd Φ
      (Ks: pctx 𝔅 𝔄) `{!PctxVRoot Ks} `{!PctxMovable Ks} `{!PctxMoveOk Ks} (ty: type 𝔅) :
    pctx_wty Kd ltd ty Kd' fd → lty_wres E L ltd Φ →
    lctx_lft_alive E L (pctx_lft Kd) → lctx_lft_alive E L (ty_lft ty) →
    typed_instr E L I +[pd ◁ₗ pctx_plug Kd ltd; ps ◁ₗ pctx_plug Ks (OfTy ty)]
      (pctx_vexpr Kd pd <-ᵇ{(ty_mty ty)} pctx_vexpr Ks ps)
      (λ _, +[pd ◁ₗ pctx_plug Kd' (OfTy ty); ps ◁ₗ pctx_plug Ks (Moved ty)])
      (λ post '-[xd; xs], λ mask π, Φ (pctx_get Kd xd.1) π →
        ∀ fb, syn_vfbytes_ok (pctx_get Ks xs.1) fb →
        (∀ fb'', pctx_bget Ks (syn_bsize 𝔅) xs.1 = Some fb'' → fb = fb'') →
        post -[(pctx_bset Kd' (fd xd.1 (pctx_get Ks xs.1)) 0 fb, xd.2); xs] mask π).
  Proof.
    intros Hw Rslv Alvd Alvt. have [? Hto] := pctx_movable_wf_to Ks ty _.
    iIntros (tid post mask iκs [xd [xs []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L I (Td & Ts & _) Obs".
    destruct xd as [xd₀ ζd]. destruct xs as [xs₀ ζs]. rewrite /memcpy.
    iDestruct "Td" as (vd Hpd) "Td". iEval (rewrite vplace_own_open) in "Td".
    iDestruct "Td" as (Hwfd Dd) "(#⧖d & ⧗d & Ownd)".
    iDestruct "Ts" as (vs Hps) "Ts". iEval (rewrite vplace_own_open) in "Ts".
    iDestruct "Ts" as (Hwfs Ds) "(#⧖s & ⧗s & Owns)".
    have Hwfs' : lty_wf (pctx_plug Ks (Moved ty)) by apply (lty_wf_plug_to Ks (OfTy ty) (Moved ty)).
    iDestruct (Alvd with "LCNT L E") as "#Alvd". iDestruct (Alvt with "LCNT L E") as "#Alvt".
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Ghalf #Halfback]]]";
      [solve_ndisj|].
    iAssert (fractional.half γh &&{↑NllftG}&&> @[pctx_lft Kd])%I as "#GAd".
    { iApply (guards_transitive with "Ghalf").
      iApply (guards_transitive with "Alvd"). iApply guards_refl. }
    iCombine "⧖d ⧖s" as "⧖m". set M := Dd `max` Ds.
    have HM: Dd ≤ M ∧ Ds ≤ M by rewrite /M; lia.
    (* The first step of the address of the destination: credits and cumulative time
       receipts. *)
    wp_bind (place_addr (pctx_vexpr Kd pd)).
    iApply (wp_cumulative_time_receipt_linear with "TIME ⧖m"); [solve_ndisj|].
    iIntros "⧗".
    iDestruct (cumulative_time_receipt_sep 1 (S M) with "⧗") as "[⧗c ⧗k]".
    iMod (cumulative_persistent_time_receipt_get_credits with "TIME ⧗c ⧖m") as "[_ £]";
      [solve_ndisj|].
    iDestruct (lc_weaken ((3 * Dd + 5) + (1 + (1 + Dd * (Dd + 1)) + 1)) with "£")
      as "[£a £r]"; [rewrite /advance_credits; nia|].
    iDestruct (invctx_interp_gcells with "I") as "[#GC I]".
    wp_bind (pctx_vexpr Kd pd).
    iApply (wp_vplace_wacc _ Kd ltd ty Kd' fd with "LFT PROPH UNIQ GAd H1 £a ⧖d ⧗d Ownd");
      [done|solve_ndisj|done|done|].
    iIntros (ld dh gh [Hdh Hgh]) "Oldd Cld". wp_pure _.
    (* Resolve the old value of the destination; its bytes. *)
    iMod (lty_wold_resolve E L ltd Φ _ dh gh Dd with "LFT LCNT PROPH UNIQ TIME E Ghalf H2 GC £r Oldd")
      as "(Obs' & H2 & %bsd & Hbsd & %Hlend & %Hald)"; [done|lia|lia|solve_lazyE|].
    have Hald' : loc_aligned ld (ty_align ty) by rewrite (pctx_wty_align _ _ _ _ _ Hw).
    (* The first step of the address of the source: credits for its access. *)
    wp_bind (place_addr (pctx_vexpr Ks ps)).
    iApply (wp_persistent_time_receipt with "TIME ⧖s"); [solve_ndisj|].
    iIntros "£s _". wp_bind (pctx_vexpr Ks ps).
    iDestruct (lc_weaken ((3 * Ds + 5) + 1 + S Ds) with "£s") as "[[£s £m] £c]";
      [rewrite /advance_credits; nia|].
    have HE : lazyE ⊆ ⊤ ∖ ↑advN by solve_lazyE.
    iApply (wp_vplace_macc _ Ks ty xs₀ ζs Ds tid ps vs _ HE Hps Hwfs with "LFT PROPH UNIQ £s ⧖s Owns").
    iIntros (ls dhs ghs bkhs [Hdhs Hghs] Hbkx) "#Wfs (%B & %Hag & Pts) Ghos Cls". wp_pure _.
    iDestruct (bytes_frz_b_length with "[Pts]") as %HlB; [by rewrite bkfrz_b|].
    have Hlend' : length bsd = ty_bsize ty by rewrite Hlend -(pctx_wty_bsize _ _ _ _ _ Hw).
    (* Move the bytes: at the backend of the root with the cells; below an unfolded union a
       value without cells, through the storages. Their check from the law of [ty]. *)
    iApply wp_fupd.
    iDestruct (lc_weaken (S ghs) with "£c") as "£c"; [lia|].
    set Q := (fractional.half γh ∗ ty.(ty_gho_own) (pctx_get Ks xs₀) dhs ghs tid)%I.
    iAssert (∀ fv v, ⌜ty.(ty_fval) (pctx_get Ks xs₀) = Some fv⌝ -∗
      ⌜fv_agree (ty_mty ty) fv v⌝ -∗ check_upd ⊤ (ty_mty ty) v True Q)%I
      with "[H2 £c Ghos]" as "Chk".
    { iIntros (fv v Hfv Hfa). iApply (ty_check_upd with "LFT [] H2 £c Ghos");
        [solve_ndisj|done|done|].
      iIntros (_). iApply (guards_transitive with "Ghalf Alvt"). }
    iApply (wp_wand _ _ _ (λ _, ∃ bs, bkmt bkhs ls bs ∗ ⌜length bs = ty_bsize ty⌝ ∗
      ⌜pb_reads_ok (syn_pbytes 𝔅) bs⌝ ∗ bytes_frz ty ld (pctx_get Ks xs₀) B ∗ Q)%I
      with "[Pts Hbsd £m Chk]").
    { destruct bkhs as [|γ bk].
      - iApply (wp_bytes_frz_memcopy with "[$GC $£m $Pts $Hbsd $Chk]"); [solve_ndisj|done|done|].
        iIntros "!>" (bs) "(Hbs & ? & ? & ? & ?)". iExists bs. iFrame.
      - have Hnc : syn_nocell 𝔅 by destruct (Hbkx ltac:(done)); apply (pctx_move_ok_nocell Ks).
        iApply (wp_bkfrz_memcopy_nocell with "Wfs Pts Hbsd Chk"); [solve_ndisj|done..]. }
    iIntros (?) "(%bs & Hbs & %Hlen & %Hrd & Cd & H2 & Ghos)".
    iMod (fupd_mask_subseteq (⊤ ∖ ↑advN)) as "Hcl"; [solve_ndisj|].
    (* Close the source, moved-out (its bytes are those of the moved value). *)
    iMod ("Cls" with "Hbs [//] [//]") as "Owns".
    (* Close the destination at the moved value. *)
    iDestruct (cumulative_time_receipt_mono (pctx_dlev Kd) with "⧗k") as "⧗k"; [lia|].
    iMod (cumulative_persistent_time_receipt with "TIME ⧗k ⧖s") as "#⧖k"; [solve_ndisj|].
    set Dn := Dd `max` (pctx_dlev Kd + Ds).
    iCombine "⧖d ⧖k" as "⧖D".
    iEval (rewrite -vbytes_frz_sized) in "Cd".
    iDestruct (vbytes_frz_vfbytes_ok with "Cd") as %Hfb.
    iEval (rewrite vbytes_frz_sized) in "Cd".
    iMod ("Cld" $! (pctx_get Ks xs₀) B dhs ghs Dn with "[%] [] Cd Ghos") as "[Td H1]".
    { rewrite /Dn. lia. }
    { iApply (persistent_time_receipt_mono with "⧖D"). rewrite /Dn. lia. }
    iDestruct (vplace_at_own_intro with "Td") as "Td".
    iMod "Hcl" as "_".
    iMod (fupd_mask_mono with "(Halfback H1 H2)") as "L"; [solve_ndisj|].
    iModIntro.
    iExists -[(pctx_bset Kd' (fd xd₀ (pctx_get Ks xs₀)) 0 B, ζd); (xs₀, ζs)]. iFrame "L I".
    iSplitR "Obs Obs'".
    { iSplitL "Td"; [iExists _; by iFrame|]. iSplit; [|done]. iExists vs. iSplit; [done|].
      iApply (vplace_own_close Ks (Moved ty) with "⧖s [⧗s]"); [done| |done].
      by rewrite (lty_vnrc_plug_eq Ks (OfTy ty) (Moved ty)). }
    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [Hπ HΦ].
    apply Hπ; [done|done|]. intros fb'' Hg. symmetry. destruct Hag as (_ & _ & Hget).
    apply Hget. by rewrite HlB.
  Qed.
End memcpy.
