base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
def cut(f, start, end, keep_end=True):
    """delete from the line containing `start` up to (excluding) the line containing `end`"""
    p=base+f
    s=open(p).read()
    assert s.count(start)==1, (f, s.count(start), start[:70])
    i=s.index(start); j=s.index(end, i)
    s=s[:i]+s[j:]
    open(p,'w').write(s)
    print("cut", f, start[:50])

# lty_rfn_bfree (lpath.v): now unused
cut('lpath.v', """  (** The refinement of a place type without an unfolded union or box has none
      ([prfn_bfree]), so its denotation at a byte tree is [prfn_den]. *)
  Lemma lty_rfn_bfree""", """  (** The same without an unfolded union ([prfn_nounion]). *)""")

# lty_bfree & co (ltype.v)
cut('ltype.v', """  (** No unfolded union ([UnionFieldLty]) and no unfolded box ([OwnPtrLty]) anywhere in [lt]
      (outside shared references, and including the referents of nested and resolved unique
      borrows). Then the denotation of a refinement of [lt] at a byte tree is
      [prfn_den] ([lty_rfn_bfree]). *)""",
  """  (** No unfolded union ([UnionFieldLty]) anywhere in [lt] (outside shared references,""")
