base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
p=base+'place_proj_rules.v'
s=open(p).read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt, (s.count(old), old[:90])
    s=s.replace(old,new)
# the posts: = instead of ≈ᵦ
s=s.replace("""        uniq_bor_future mw π ≈ᵦ prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""",
"""        uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""")
s=s.replace("""        uniq_bor_future (phd xl1).1 π ≈ᵦ prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""",
"""        uniq_bor_future (phd xl1).1 π = prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""")
s=s.replace("""          uniq_bor_future mw π ≈ᵦ prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""",
"""          uniq_bor_future mw π = prfn_den (lty_rfn (pctx_plug K' (Blocked ty α))""")
rep("""      ([≈ᵦ]), the denotation of its unfolded referent with the new borrow at the hole. *)""",
"""      the denotation of its unfolded referent with the new borrow at the hole. *)""")
rep("""    iMod (ghost_giveup_vplace_uniq_beq E L α (pctx_plug K' (Blocked ty α))
      with "LFT LCNT TIME PROPH UNIQ E L ⧗g P") as "[L Obs']";
      [done..|exact (proj_unf_nounion _ _ _ _ _ _ _ _ _ _ _ (Blocked ty α) Hu ltac:(done))|].""",
"""    iMod (ghost_giveup_vplace_uniq E L α (pctx_plug K' (Blocked ty α))
      with "LFT LCNT TIME PROPH UNIQ E L ⧗g P") as "[L Obs']"; [done..|].""")
# delete the nounion helpers
i=s.index("""  Local Lemma ltys_nounion_fix {𝔄l} (lts: hlist lty 𝔄l) :""")
j=s.index("""  Lemma proj_unf_nounion""")
k=s.index("\n", s.index("""      try apply hmap_ofty_nounion; try done; try (by apply IHHu); simpl; split_and!; try done; by apply IHHu.
  Qed."""))
# find the end of proj_unf_nounion (its Qed)
qed=s.index("  Qed.", j)+len("  Qed.\n")
s=s[:i]+s[qed:]
open(p,'w').write(s)
print("place_proj_rules.v patched")
