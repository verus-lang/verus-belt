root='~/verus-belt-exactbytes/src/lambda_verus/'
def cut(f, start, end):
    p=root+f
    s=open(p).read()
    assert s.count(start)==1, (f, s.count(start), start[:70])
    i=s.index(start); j=s.index(end, i)
    assert j>i
    s=s[:i]+s[j:]
    open(p,'w').write(s)
    print("cut", f, start[:48].replace("\n"," "))

# ---- syn_type.v: the box-erasure vocabulary ----
cut('prophecy/syn_type.v',
"""(** ** Equality up to the bytes of boxes""",
"""(** The final value of a unique borrow does not depend on the current value in the type of""")
cut('prophecy/syn_type.v',
"""(** The prophetic value of a value with erased bytes has the same erasure. *)""",
"""(** * MiniRust types and values of syntactic types""")

# ---- bytes_layout.v: prfn_nounion and the beq laws ----
cut('typing/bytes_layout.v',
  """(** The refinements with no unfolded union outside the nested unique borrows (the pointees of
    the boxes included; unfolded boxes are allowed). Their denotation at a byte tree is
    [prfn_den] up to the bytes of the boxes ([prfn_den_bt_beq]). *)""",
  """(** * Shared values""")

# ---- lpath.v: lty_rfn_nounion ----
cut('typing/lpath.v',
  """  (** The same without an unfolded union ([prfn_nounion]). *)""",
  """  (** If a new hole refinement [r'] depends on what [r] depends on (and [ζl']), so does""")

# ---- ltype.v: lty_nounion ----
cut('typing/ltype.v',
  """  (** No unfolded union ([UnionFieldLty]) anywhere in [lt] (outside shared references,""",
  """  (** Foldable for a lender at a position of kind [k]""")
