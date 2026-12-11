base='~/verus-belt-exactbytes/src/lambda_verus/typing/examples/'
p=base+'place_proj.v'
s=open(p).read()
s=s.replace("""    intros mw me ?? Hf. apply Hp; [done..|]. apply (beq_nobox (𝔄:=Aₛ)); [done|exact Hf].""",
"""    intros mw me ?? Hf. by apply Hp.""")
s=s.replace("""    intros mw me ?? Hf. apply Hp; [done..|]. apply (beq_nobox (𝔄:=sliceₛ i32ₛ)); [done|exact Hf].""",
"""    intros mw me ?? Hf. by apply Hp.""")
open(p,'w').write(s)
p=base+'tstruct_proj.v'
s=open(p).read()
s=s.replace("""    intros mw me H1 H2 H3. apply Hp; [done|done|]. rewrite ->(syn_beq_nobox (𝔄:=Sₛ)) in H3; [|done]. rewrite H3. reflexivity.""",
"""    intros mw me H1 H2 H3. apply Hp; [done|done|]. by rewrite H3.""")
open(p,'w').write(s)
print("examples patched")
