p='~/verus-belt-exactbytes/tools/interface/manifest.txt'
s=open(p).read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt, (s.count(old), old[:80])
    s=s.replace(old,new)
# deleted items
rep("""print lty_bfree -- no unfolded union (`UnionFieldLty`) and no unfolded box (`OwnPtrLty`) in the place type, outside shared references and resolved borrows
print lty_nounion -- no unfolded union (`UnionFieldLty`) in the place type (unfolded boxes allowed)
""","")
rep("""check tctx_drop_vplace_uniq -- give up a unique-borrow place, no step (blocked or prophecy-independent leaves) (no unfolded union or box, `lty_bfree`)
check tctx_drop_vplace_uniq_b -- the same with unfolded unions: the final value is the denotation at a byte tree pinned at the blocked leaves (`prfn_den_bt`, `prfn_bpins_t`)
check type_giveup_vplace_uniq_instr -- give up a unique-borrow place in a step (any referent with no blocked whole referent of a unique borrow, `lty_nblkref`, and no unfolded union or box, `lty_bfree`; partial resolution)
check type_giveup_vplace_uniq_beq_instr -- the same with unfolded boxes, up to the bytes of the boxes (`≈ᵦ`)
check type_giveup_vplace_uniq_b_instr -- the same with unfolded unions (the final value at a pinned byte tree)
""",
"""check tctx_drop_vplace_uniq -- give up a unique-borrow place, no step (blocked or prophecy-independent leaves): the final value is the denotation of the referent (`prfn_den`)
check type_giveup_vplace_uniq_instr -- give up a unique-borrow place in a step (any referent with no blocked whole referent of a unique borrow, `lty_nblkref`; partial resolution): the final value is the denotation of the referent
""")
rep("lty_rfn prfn_den prfn_den_bt prfn_bpins_t lty_nrc", "lty_rfn prfn_den lty_nrc")
open(p,'w').write(s)
print("manifest patched")
