import glob
root='~/verus-belt-exactbytes/src/lambda_verus/typing/'
subs = [
("apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok|done].",
 "apply lty_sleaf_comp; [done|done|done|solve_typing|solve_lty_shrok]."),
("apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing| |done].",
 "apply lty_sleaf_comp; [done|done|by vm_compute|solve_typing| ]."),
("apply crleaf_shrblk; [apply _|done|done]",
 "apply crleaf_shrblk; [apply _|done]"),
("""      [solve_typing|solve_lty_shrin|solve_lty_shrin].""",
 """      [solve_typing|solve_lty_shrin]."""),
("""    by apply lty_sleaf_shrblk; [solve_typing|solve_lty_shrin|solve_lty_shrin] |""",
 """    by apply lty_sleaf_shrblk; [solve_typing|solve_lty_shrin] |"""),
("apply tctx_drop_vplace_uniq; [solve_typing|done|done|done].",
 "apply tctx_drop_vplace_uniq; [solve_typing|done|done]."),
("""      { apply (type_giveup_vplace_uniq_instr _ _ _ vs α
          (GStructLty T_head true +[OfTy Ut; OfTy (slice_ty u32t)]));
          [solve_typing|solve_typing|done|done]. }""",
 """      { apply (type_giveup_vplace_uniq_instr _ _ _ vs α
          (GStructLty T_head true +[OfTy Ut; OfTy (slice_ty u32t)]));
          [solve_typing|solve_typing|done]. }"""),
]
n=0
for f in sorted(glob.glob(root+'*.v')) + sorted(glob.glob(root+'examples/*.v')):
    s=open(f).read(); o=s
    for old,new in subs:
        s=s.replace(old,new)
    if s!=o:
        open(f,'w').write(s); n+=1; print("patched", f.split('/')[-1])
print(n, "files")
