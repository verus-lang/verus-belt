base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
def patch(f, subs):
    p=base+f
    s=open(p).read()
    for old,new,cnt in subs:
        assert s.count(old)==cnt, (f, s.count(old), old[:90])
        s=s.replace(old,new)
    open(p,'w').write(s)
    print("patched", f)

# ---- bytes_layout.v: the fields-in exactness at any struct flag ----
patch('bytes_layout.v', [(
"""Lemma prfn_bexact_fields_in {𝔄l} L (xs: plist (~~) 𝔄l) t π :
  prfn_bexact (prfn_fields_in L xs) t π.
Proof.
  rewrite /prfn_fields_in /=. generalize (struct_offs L 𝔄l) as offs.
  induction 𝔄l as [|𝔄 𝔄l IH]; intros offs; [done|]. destruct xs as [x xs].
  split; [apply prfn_bexact_inl|apply IH].
Qed.""",
"""Lemma prfn_bexact_fields_in {𝔄l} L u (xs: plist (~~) 𝔄l) t π :
  prfn_bexact (𝔄:=gstructₛ L u 𝔄l)
    (inr (pmap (G:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) (λ _ x, inl (PlaceIn x)) xs)) t π.
Proof.
  generalize (struct_goffs L u 𝔄l) as offs.
  induction 𝔄l as [|𝔄 𝔄l IH]; intros offs; [done|]. destruct xs as [x xs].
  split; [apply prfn_bexact_inl|apply IH].
Qed.""", 1)])

# ---- place_slice_uniq.v ----
patch('place_slice_uniq.v', [(
"""      + by apply lty_rfn_bfree.
      + intros π. by rewrite lty_rfn_asslice_slice prfn_den_fields_in.""",
"""      + intros. rewrite lty_rfn_asslice_slice /prfn_fields_in.
        apply prfn_bexact_fields_in.
      + intros π. by rewrite lty_rfn_asslice_slice prfn_den_fields_in.""", 1)])

# ---- slice_uniq_place.v (two identical sites) ----
patch('slice_uniq_place.v', [(
"""|intros t π _ j e He; rewrite /r /= list_lookup_fmap in He; apply fmap_Some in He as [? [_ ->]]; apply prfn_bpins_t_in|by apply lty_rfn_bfree|apply lty_rfn_slice_den|""",
"""|intros t π _ j e He; rewrite /r /= list_lookup_fmap in He; apply fmap_Some in He as [? [_ ->]]; apply prfn_bpins_t_in|intros t π j e He; rewrite /r /= list_lookup_fmap in He; apply fmap_Some in He as [? [_ ->]]; apply prfn_bexact_inl|apply lty_rfn_slice_den|""", 2)])

# ---- place_fat.v ----
patch('place_fat.v', [(
"""  Lemma tstruct_fplace_bfree {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) :
    lty_bfree (tstruct_fplace L tyl ty).
  Proof.
    rewrite tstruct_fplace_eq /= ltys_bfree_fix.
    induction (tyl h++ +[slice_ty ty]); simpl; [done|by split].
  Qed.""",
"""  Lemma tstruct_fplace_bexact {𝔄l 𝔅} L (tyl: typel 𝔄l) (ty: type 𝔅) x ζm q t π :
    prfn_bexact (lty_rfn (tstruct_fplace L tyl ty) x ζm q) t π.
  Proof.
    rewrite lty_rfn_tstruct_fplace /prfn_fields_in. apply prfn_bexact_fields_in.
  Qed.""", 1),(
"""apply lty_rfn_bfree, tstruct_fplace_bfree|apply tstruct_fplace_den|""",
"""intros ??; apply tstruct_fplace_bexact|apply tstruct_fplace_den|""", 1)])
