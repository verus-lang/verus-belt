From lrust.typing Require Export pcell.
From lrust.typing Require Import programs uniq_util bytes_layout.
From guarding Require Import guard tactics.
From lrust.lifetime Require Import lifetime_full guarded_bor.
Set Default Proof Using "Type".

(** * Borrows of the contents of a [PCell]

[PCell::borrow] gives a shared reference [&shr{κ} ty] to the contents of a cell, given shared
references to the cell and to its permission: the guards of the move right and of the
permission give a guard of the contents ((L2), [gcell_share]; for a zero-sized cell, the move
right is in the permission, [gcell_perm_guards]), which are the bytes of the
contents at the location of the cell ([bytes_own ty l x]). [PCell::borrow_mut] gives a unique
borrow [&uniq{κ} ty] of the contents, given a shared reference to the cell and a unique
borrow of the permission: the contents are lent ((L3p), [pcell_lend_uniq]); the prophecy of
the permission [(g, x)] is resolved to [(g, x')] with [x'] the prophecy of the new borrow.

The place rules then apply below the borrows: field reads and writes, reborrows,
shared reads. When [κ] ends, the cell (whose shared reference was at [κ]) can be moved: the
contents are back in the instance. *)

Implicit Type 𝔄 𝔅: syn_type.

Section cell_borrow.
  Context `{!typeG Σ}.

  Definition PCellBorrow : val := (λ: ["pcell"; "perm"], "pcell")%V.

  Lemma type_pcell_borrow_instr {𝔄} κ (ty: type 𝔄) p q E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &shr{κ} (cell_points_to_ty ty)]
      (PCellBorrow [p; q]) (λ v, +[v ◁ᵥ &shr{κ} ty])
      (λ post '-[(l, g); (_, (g', x))], λ mask π, g = g' ∧ post -[(l, x)] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[l g] [[l' [g' x]] []]])
      "#LFT #LCNT #TIME #PROPH _ #E L $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p") as (vp Hp wp dp [-> Hwp]) "[#⧖p #Own]".
    rewrite -ty_val_eq in Hwp.
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q #Own']".
    rewrite /PCellBorrow.
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind q. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    destruct dp as [|dp]; [done|]. destruct dq as [|dq]; [done|].
    set D := dp `max` dq.
    iDestruct "Own" as "(%Hvrp & #Gp & _ & _)". iDestruct "Own'" as "(_ & _ & [#Pt #TyShr])".
    iDestruct "Pt" as (γ fv Hfv Hid) "[#Hp #Gb]".
    have Hpm := cell_id_pmeta g x Hid. have Hvm := pcell_vmty ty g x Hpm.
    iAssert (⧖(S D))%I as "#⧖D".
    { rewrite /D Nat.succ_max_distr persistent_time_receipt_sep. by iFrame "⧖p ⧖q". }
    (* (L2): the guards of the move right and of the permission give a guard of the
       contents *)
    iDestruct (guard_pcell_mr _ _ (syn_wlm 𝔄) l g γ with "[] Gp") as "Ga"; [by rewrite Hvm|].
    iEval (rewrite Hvm) in "Ga".
    iDestruct (lguards_weaken_later _ _ _ _ (S D + 1) with "Ga") as "Ga'"; [lia|].
    iDestruct (lguards_weaken_later _ _ _ _ (S D + 1) with "Gb") as "Gb'"; [lia|].
    iDestruct (gcell_perm_guards with "Ga' Gb'") as "[GaD GbD]".
    iDestruct "Hp" as "(_ & #GI & _)".
    (* (L2f): freeze the contents at [κ]; the shared reference is to the frozen bytes *)
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Gh #Back]]]"; [solve_ndisj|].
    iAssert (|={⊤}=> fractional.half γh ∗ (fractional.half γh &&{↑NllftG}&&> @[κ]))%I
      with "[H1]" as ">[H1 #Gκ]".
    { leaf_open "Gh" with "H1" as "[InterpL back]". { solve_ndisj. }
      iDestruct (Alv with "LCNT InterpL E") as "#Alv".
      iMod ("back" with "InterpL") as "$". iModIntro.
      iApply (guards_transitive with "Gh Alv"). }
    iApply (wp_persistent_time_receipt with "TIME ⧖D"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken ((S D + 1) + (1 + (S D + 1)) + (S dp + 1)) with "£") as "[[£1 £2] £3]";
      [rewrite /advance_credits; lia|].
    iDestruct (vbytes_grd_trans_r with "Gκ Gp") as "Gp'".
    iMod (vbytes_grd_aligned with "Gp' H1 £3") as "[H1 %Hal]"; [solve_ndisj|].
    iMod (gcell_freeze with "LFT GI GaD GbD Gκ H1 £1 £2") as "[H1 (%qf & %fbs & #Gs)]";
      [solve_ndisj|].
    iDestruct (lguards_weaken_later _ _ _ _ (S D + 1) with "Gs") as "GsD"; [lia|].
    iDestruct (gcell_share_frz with "GI GaD GbD GsD") as "#Gc"; [solve_ndisj|].
    iEval (rewrite gcont_c_loc) in "Gc".
    iMod (fupd_mask_mono with "(Back H1 H2)") as "L"; [solve_ndisj|].
    wp_rec. iFrame "L". iExists -[(l, x)]. iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs"). by intros π [_ ?]. }
    iSplit; [|done]. rewrite tctx_val_val. iExists (S D).
    iSplit. { iPureIntro. by rewrite -ty_val_eq -(pcell_val l g x Hpm). }
    iFrame "⧖D". rewrite /= /by_succ.
    have Hvs : ty_vvalid ty l x by rewrite -(pcell_vvalid ty l g x Hpm).
    iSplit; [done|]. iSplit.
    - iSplit; [done|]. iExists fbs. rewrite (vbytes_frz_gcont_c ty l x fv) //.
      by rewrite -(pcell_align ty).
    - iApply (ty_shr_depth_mono with "TyShr"); lia.
  Qed.

  Definition PCellBorrowMut : val := (λ: ["pcell"; "perm"], "pcell")%V.

  (** The metadata of the contents is learnt by opening the borrow of the permission. *)
  Lemma type_pcell_borrow_mut_instr {𝔄} κ (ty: type 𝔄) p q E L I :
    lctx_lft_alive E L κ →
    typed_instr E L I
      +[p ◁ᵥ &shr{κ} (pcell_ty (syn_wlm 𝔄)); q ◁ᵥ &uniq{κ} (cell_points_to_ty ty)]
      (PCellBorrowMut [p; q]) (λ v, +[v ◁ᵥ &uniq{κ} ty])
      (λ post '-[(l, g); bor], λ mask π,
        let '(_, (g', x), _, _, _, _) := bor in g = g' ∧
        ∀ bor', uniq_bor_current bor' = x →
          uniq_bor_future bor' π = (uniq_bor_future bor π).2 →
          (uniq_bor_future bor π).1 = g →
          uniq_bor_loc bor' = l →
          post -[bor'] mask π).
  Proof.
    iIntros (Alv tid post mask iκs [[l g] [[[[[[l' [g' x]] ξi] di] gi] ξidx] []]])
      "#LFT #LCNT #TIME #PROPH #UNIQ #E L $ (p & q & _) #Obs".
    iMod (proph_obs_sat with "PROPH Obs") as "(% & <- & _)"; [done|].
    iDestruct (tctx_val_elim with "p") as (vp Hp wp dp [-> Hwp]) "[#⧖p #Own]".
    rewrite -ty_val_eq in Hwp.
    iDestruct (tctx_val_elim with "q") as (vq Hq wq dq [-> Hwq]) "[#⧖q Uniq]".
    iDestruct "Uniq" as "(#Incl & _ & [%Hle1 %Hle2] & Body)".
    rewrite /PCellBorrowMut.
    wp_bind p. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    wp_bind q. iApply (wp_wand with "[]"); [by iApply wp_eval_path|]. iIntros (? ->).
    destruct dp as [|dp]; [done|]. iDestruct "Own" as "(%Hvrp & #Gp & _ & _)".
    set D := S dp `max` dq.
    iAssert (⧖D)%I as "#⧖D"; [rewrite persistent_time_receipt_sep; by iFrame "⧖p ⧖q"|].
    iApply wp_fupd.
    iApply (wp_persistent_time_receipt with "TIME ⧖D"); [done|]. iIntros "£ _".
    iDestruct (lc_weaken (1 + (5 + (S dp + 1) + (1 + (S dp + 1)) + (S dp + 1))) with "£")
      as "[£o £l]"; [rewrite /advance_credits; lia|].
    iMod (llctx_interp_make_guarded with "L") as (γh) "[H1 [H2 [#Gh #Back]]]"; [solve_ndisj|].
    iAssert (|={⊤ ∖ ↑advN}=> fractional.half γh ∗ (fractional.half γh &&{↑NllftG}&&> @[κ]))%I
      with "[H1]" as ">[H1 #Gκ]".
    { leaf_open "Gh" with "H1" as "[InterpL back]". { solve_ndisj. }
      iDestruct (Alv with "LCNT InterpL E") as "#Alv".
      iMod ("back" with "InterpL") as "$". iModIntro.
      iApply (guards_transitive with "Gh Alv"). }
    (* open the borrow of the permission, to learn its registry entry and its [cell_id] *)
    iMod (uniq_body_open κ (cell_points_to_ty ty) with "LFT UNIQ Gκ Gκ Incl Body H1 H2 £o")
      as "(H2 & ⧗ & #⧖b & [Pt Gho] & Bytes & Close)".
    iDestruct (cell_own_pers with "Pt") as (γ fv Hfv Hid) "#Hp".
    iDestruct ("Close" $! (g, x) di gi with "[Pt Gho Bytes] ⧗") as "Cl".
    { iNext. by iFrame "⧖b Pt Gho Bytes". }
    iMod (fupd_mask_mono with "Cl") as "[Body H1]"; [solve_ndisj|].
    have Hpm := cell_id_pmeta g x Hid.
    (* (L3p): lend the contents *)
    iMod (pcell_lend_uniq ty κ l g γ (S dp + 1) l' x ξi di gi ξidx tid with
      "LFT PROPH UNIQ Hp Gp Incl Gκ H1 £l Body") as (ζi ζidx) "(#Obsl & Body & H1)";
      [first [apply _|solve_lazyE|solve_ndisj|done]..|].
    iMod (fupd_mask_mono with "(Back H1 H2)") as "$"; [solve_ndisj|].
    wp_rec. iModIntro. iExists -[(l, x, ζi, di, gi, ζidx)].
    iSplitR "Obs"; last first.
    { iCombine "Obsl Obs" as "Obs2". iApply (proph_obs_impl with "Obs2").
      intros π [Hl [_ Hpost]]. apply Hpost; [done| | |done]; by rewrite /uniq_bor_future /= Hl. }
    iSplit; [|done]. rewrite tctx_val_val. iExists D.
    iSplit. { iPureIntro. rewrite -ty_val_eq. rewrite (pcell_val l g x Hpm) in Hwp. exact Hwp. }
    iFrame "⧖D". iFrame "Incl Body". iPureIntro. split; [|lia].
    by rewrite -(pcell_vvalid ty l g x Hpm).
  Qed.
End cell_borrow.
