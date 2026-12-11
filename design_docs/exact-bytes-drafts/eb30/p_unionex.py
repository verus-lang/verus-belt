root='~/verus-belt-exactbytes/src/lambda_verus/'
def patch(f, subs):
    p=root+f
    s=open(p).read()
    for old,new,cnt in subs:
        assert s.count(old)==cnt, (f, s.count(old), old[:90])
        s=s.replace(old,new)
    open(p,'w').write(s)
    print("patched", f)

# the bytes of a blocked leaf, normalized
patch('typing/lstate.v', [
("""Lemma length_place_ghostb_v {𝔄} (x₀: ~~𝔄) ζi π : length (PlaceGhostB x₀ ζi π) = syn_vbsize x₀.""",
 """(** The final bytes of a reborrow of a sized type, normalized ([bfit]). *)
Lemma fit_place_ghostb {𝔄} (x₀: ~~𝔄) ζi n π :
  syn_sized 𝔄 → n = syn_bsize 𝔄 →
  fit n (PlaceGhostB x₀ ζi π) = bfit 𝔄 ((π (uniq_prvar x₀ ζi)).2.1).
Proof.
  intros Hs ->. rewrite /PlaceGhostB (syn_vbsize_sized x₀ Hs) fit_length; [|apply length_fit].
  rewrite /bfit. by destruct (syn_sized 𝔄).
Qed.

Lemma length_place_ghostb_v {𝔄} (x₀: ~~𝔄) ζi π : length (PlaceGhostB x₀ ζi π) = syn_vbsize x₀.""", 1),
])

# examples/union.v: the two give-ups at the = form
patch('typing/examples/union.v', [
("""([tctx_drop_vplace_uniq_b]): the final
  chunks of [u] come from the final bytes of the reborrow.""",
 """([tctx_drop_vplace_uniq]): the final
  chunks of [u] are its chunks with the final bytes of the reborrow overlaid at the field
  ([uover]).""", 1),
("""  ([tctx_drop_vplace_uniq_b]). The final chunks of [u] are those of the final bytes of the
  reborrow at field [a] ([bfit]: at the size of [u32]).""",
 """  ([tctx_drop_vplace_uniq]). The final chunks of [u] are its chunks with the final bytes of the
  reborrow overlaid at field [a] ([uover], [bfit]: at the size of [u32]).""", 1),
("""      uniq_bor_future (𝔄:=Uₛ) m π =
        (union_merge UL Ul (uniq_bor_current m).1 0%fin (bfit (intₛ u32) (uniq_bor_fbytes r π)),
         ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π))) →
      post r mask π.""",
 """      uniq_bor_future (𝔄:=Uₛ) m π =
        (uover (union_chs UL Ul) (uniq_bor_current m).1 (union_off UL Ul 0)
           (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)),
         ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π))) →
      post r mask π.""", 1),
("""      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq_b; [solve_typing|done|done]. }""",
 """      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|done]. }""", 1),
("""    intros [Hs Hp]. split; [exact Hs|]. split; [by apply uothers_nocell_of_l|]. intros m1 Hm1 t Hpin Hfut.
    destruct u0 as [cs [o0 [o1 []]]]. destruct o0 as [y|]; [|by destruct Hs]. clear Hs.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
    have Hpin' : prfn_bpins_t (𝔄:=Uₛ) (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost y ζi))) t π := Hpin.
    have Hfut' : uniq_bor_future (𝔄:=Uₛ) (l, (cs, -[Some y; o1]), ξi, d, g, idx) π =
      prfn_den_bt (𝔄:=Uₛ) (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost y ζi))) t π := Hfut.
    clear Hpin Hfut.
    rewrite /prfn_union in Hpin'. rewrite /Uₛ in Hpin'. cbn [prfn_bpins_t snd] in Hpin'.
    rewrite psum_all_off_pinj prfn_bpins_t_inl in Hpin'. cbn [place_rfn_bpin_at PlaceGhost] in Hpin'.
    rewrite /tslice /bt_slice in Hpin'. cbn [bt_bytes] in Hpin'.
    rewrite prfn_den_bt_union prfn_den_bt_inl /fslice /union_off in Hfut'. rewrite Hpin' in Hfut'.
    have Hy : y1 = y by rewrite Hm1.
    subst y1. apply Hp; [done|]. rewrite Hfut'. reflexivity.""",
 """    intros [Hs Hp]. split; [exact Hs|]. split; [by apply uothers_nocell_of_l|]. intros m1 Hm1 Hfut.
    destruct u0 as [cs [o0 [o1 []]]]. destruct o0 as [y|]; [|by destruct Hs]. clear Hs.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
    have Hfut' : uniq_bor_future (𝔄:=Uₛ) (l, (cs, -[Some y; o1]), ξi, d, g, idx) π =
      prfn_den (𝔄:=Uₛ) (prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost y ζi))) π := Hfut.
    clear Hfut.
    rewrite prfn_den_union prfn_bmask_inl /= in Hfut'.
    rewrite (fit_place_ghostb y ζi _ π) // in Hfut'.
    have Hy : y1 = y by rewrite Hm1.
    subst y1. apply Hp; [done|]. rewrite Hfut'. reflexivity.""", 1),
])

# the second site (get_su_a_mut)
patch('typing/examples/union.v', [
("""  borrowed, and the borrow given up with the field blocked ([tctx_drop_vplace_uniq_b]: the pin
  of the blocked leaf at the offset of [u.a] in the region).""",
 """  borrowed, and the borrow given up with the field blocked ([tctx_drop_vplace_uniq]: the final
  bytes of the reborrow overlaid at the offset of [u.a] in the chunks of [u]).""", 1),
("""        -[phd (uniq_bor_current (𝔄:=Sₛ) m);
          (union_merge UL Ul (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1 0%fin
             (bfit (intₛ u32) (uniq_bor_fbytes r π)),
           ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π)))] →""",
 """        -[phd (uniq_bor_current (𝔄:=Sₛ) m);
          (uover (union_chs UL Ul) (phd (ptl (uniq_bor_current (𝔄:=Sₛ) m))).1
             (union_off UL Ul 0) (Some <$> bfit (intₛ u32) (uniq_bor_fbytes r π)),
           ponly (Xl:=Ul) 0%fin (Some (uniq_bor_future r π)))] →""", 1),
("""      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq_b; [solve_typing|done|]. simpl. split_and!; done. }""",
 """      { apply (tctx_incl_frame_l +[_] +[] +[_]). apply tctx_drop_vplace_uniq; [solve_typing|done|]. simpl. split_and!; done. }""", 1),
("""    intros [Hs Hp]. split; [exact Hs|]. split; [by apply uothers_nocell_of_l|]. intros m1 Hm1 t Hpin Hfut.
    destruct u0 as [cs [o0 [o1 []]]]. destruct o0 as [y|]; [|by destruct Hs]. clear Hs.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
    set ru := prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost y ζi)).
    have Hpin' : prfn_bpins_t (𝔄:=Sₛ) (inr (inl (PlaceIn x1) -:: ru -:: -[])) t π := Hpin.
    have Hfut' : uniq_bor_future (𝔄:=Sₛ) (l, -[x1; (cs, -[Some y; o1])], ξi, d, g, idx) π =
      prfn_den_bt (𝔄:=Sₛ) (inr (inl (PlaceIn x1) -:: ru -:: -[])) t π := Hfut.
    clear Hpin Hfut.
    rewrite /Sₛ in Hpin' Hfut'. cbn [prfn_bpins_t pall_off struct_goffs head tail default] in Hpin'.
    destruct Hpin' as [_ [Hpin' _]].
    cbn [prfn_den_bt pmap_off struct_goffs head tail default Sl] in Hfut'.
    set o := default 0%nat (head (tail (struct_offs SL Sl))) in Hpin' Hfut'.
    rewrite /ru /prfn_union /Uₛ in Hpin'. cbn [prfn_bpins_t snd] in Hpin'.
    rewrite psum_all_off_pinj prfn_bpins_t_inl in Hpin'. cbn [place_rfn_bpin_at PlaceGhost] in Hpin'.
    rewrite /tslice /bt_slice in Hpin'. cbn [bt_bytes] in Hpin'.
    rewrite /ru prfn_den_bt_union prfn_den_bt_inl /fslice /union_off in Hfut'. rewrite Hpin' in Hfut'.
    have Hy : y1 = y by rewrite Hm1. rewrite Hy. clear Hm1 Hy.
    apply Hp; [done|]. rewrite Hfut'. reflexivity.""",
 """    intros [Hs Hp]. split; [exact Hs|]. split; [by apply uothers_nocell_of_l|]. intros m1 Hm1 Hfut.
    destruct u0 as [cs [o0 [o1 []]]]. destruct o0 as [y|]; [|by destruct Hs]. clear Hs.
    destruct m1 as [[[[[l1 y1] ζi] d1] g1] idx1]. cbn [uniq_bor_current] in Hm1.
    set ru := prfn_union (UL:=UL) (𝔄l:=Ul) 0%fin cs (inl (PlaceGhost y ζi)).
    have Hfut' : uniq_bor_future (𝔄:=Sₛ) (l, -[x1; (cs, -[Some y; o1])], ξi, d, g, idx) π =
      prfn_den (𝔄:=Sₛ) (inr (inl (PlaceIn x1) -:: ru -:: -[])) π := Hfut.
    clear Hfut.
    rewrite /Sₛ in Hfut'. cbn [prfn_den pmap head tail default Sl] in Hfut'.
    rewrite /ru prfn_den_union prfn_bmask_inl /= ?prfn_den_inl in Hfut'.
    rewrite (fit_place_ghostb y ζi _ π) // in Hfut'.
    have Hy : y1 = y by rewrite Hm1. rewrite Hy. clear Hm1 Hy.
    apply Hp; [done|]. rewrite Hfut'. reflexivity.""", 1),
])
