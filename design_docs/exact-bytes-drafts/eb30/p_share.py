base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
def patch(f, subs):
    p=base+f
    s=open(p).read()
    for old,new,cnt in subs:
        assert s.count(old)==cnt, (f, s.count(old), old[:90])
        s=s.replace(old,new)
    open(p,'w').write(s)
    print("patched", f)

patch('place_share.v', [
("""  | lty_sleaf_shrblk b lt β :
      lctx_lft_incl E L α β → lty_bfree lt → lty_shrin lt →""",
 """  | lty_sleaf_shrblk b lt β :
      lctx_lft_incl E L α β → lty_shrin lt →""", 1),
("""  (* A sized compound place, shared as a whole ([lty_shrok]; without unfolded boxes and unions,
     [lty_bfree]: the shared value is the value of the place), becomes shared-blocked. *)
  | lty_sleaf_comp lt :
      lty_leafb lt = false → lty_is_cpd lt → syn_sized 𝔄 → lctx_lft_alive E L α →
      lty_shrok E L α lt → lty_bfree lt →""",
 """  (* A sized compound place, shared as a whole ([lty_shrok]; its shared value is the value of
     the place, by the exactness of its byte tree), becomes shared-blocked. *)
  | lty_sleaf_comp lt :
      lty_leafb lt = false → lty_is_cpd lt → syn_sized 𝔄 → lctx_lft_alive E L α →
      lty_shrok E L α lt →""", 1),
])

patch('place_res_ops.v', [
("""  | crleaf_shrblk {𝔄} (lt: lty 𝔄) β :
      Copy (lty_fold lt) → lty_bfree lt → lty_shrin lt → lty_crleaf 𝔄 (ShrBlocked lt β)""",
 """  | crleaf_shrblk {𝔄} (lt: lty 𝔄) β :
      Copy (lty_fold lt) → lty_shrin lt → lty_crleaf 𝔄 (ShrBlocked lt β)""", 1),
("""  | lty_rleaf_shrblk lt β : lty_bfree lt → lty_shrin lt → lty_rleaf (ShrBlocked lt β) (lty_fold lt) β""",
 """  | lty_rleaf_shrblk lt β : lty_shrin lt → lty_rleaf (ShrBlocked lt β) (lty_fold lt) β""", 1),
("""  | vcleaf_shrblk {𝔄} (lt: lty 𝔄) β : lty_bfree lt → lty_shrin lt → lty_vcleaf 𝔄 (ShrBlocked lt β)""",
 """  | vcleaf_shrblk {𝔄} (lt: lty 𝔄) β : lty_shrin lt → lty_vcleaf 𝔄 (ShrBlocked lt β)""", 1),
])

patch('place_share_comp.v', [
("""    lty_vcl lt → lty_shrinb false lt → lty_bfree lt ∧ lty_vcleaf 𝔄 lt.""",
 """    lty_vcl lt → lty_shrinb false lt → lty_vcleaf 𝔄 lt.""", 1),
])

patch('place_share_comp.v', [(
"""  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl i lt IH|
      𝔄 lto tyo κo κlo IHo|] using lty_ind'; intros Hv Hs; simpl in Hv; try done.
    - split; [done|constructor].
    - (* A struct. *)
      destruct Hv as [-> Hv]. destruct Hs as (Hnz & Hs). rewrite ltys_shrin_fix in Hs.
      rewrite lty_bfree_struct.
      have [Hb Hl] : ltys_bfree lts ∧ ltys_vcleaf 𝔄l lts.
      { clear Hnz. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [split; [done|constructor]|].
        destruct Hv as [Hv1 Hv2], Hs as [Hs1 Hs2].
        destruct (Hlt Hv1 Hs1) as [Hb1 Hl1]. destruct (IH' Hv2 Hs2) as [Hb2 Hl2].
        split; [by split|by constructor]. }
      split; [done|]. by constructor.
    - (* A shared-blocked place. *)
      destruct Hs as [Hs _]. destruct (IHc Hv Hs) as [Hb _]. split; [done|]. by constructor.
  Qed.""",
"""  Proof.
    induction 𝔄, lt as [𝔄 ty| |𝔄 lt κ IH|𝔄 n lt IH|𝔄l L u lts IH|𝔄 ltc α IHc|𝔄l EL tyl i lt IH|
      𝔄 lt κ IH| |𝔄 lt κ IH| | |𝔄 n lt IH|𝔄 lt1 lt2 px IH1 IH2|𝔄 n ? ty lt IH|𝔄l UL tyl i lt IH|
      𝔄 lto tyo κo κlo IHo|] using lty_ind'; intros Hv Hs; simpl in Hv; try done.
    - constructor.
    - (* A struct. *)
      destruct Hv as [-> Hv]. destruct Hs as (Hnz & Hs). rewrite ltys_shrin_fix in Hs.
      have Hl : ltys_vcleaf 𝔄l lts.
      { clear Hnz. induction IH as [|𝔅 𝔅l lt lts Hlt _ IH']; [constructor|].
        destruct Hv as [Hv1 Hv2], Hs as [Hs1 Hs2].
        constructor; [by apply Hlt|by apply IH']. }
      by constructor.
    - (* A shared-blocked place. *)
      destruct Hs as [Hs _]. by constructor.
  Qed.""", 1)])
