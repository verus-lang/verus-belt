base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
def patch(f, subs):
    p=base+f
    s=open(p).read()
    for old,new,cnt in subs:
        assert s.count(old)==cnt, (f, s.count(old), old[:90])
        s=s.replace(old,new)
    open(p,'w').write(s)
    print("patched", f)

patch('lstate.v', [
("""Lemma fit_length n fbs : length fbs = n → fit n fbs = fbs.""",
 """Lemma fit_fit n fbs : fit n (fit n fbs) = fit n fbs.
Proof. apply fit_length, length_fit. Qed.

Lemma fit_length n fbs : length fbs = n → fit n fbs = fbs.""", 1),
])

patch('bmask_plug.v', [
("""Lemma chunks_map_ext chs rc F G :""",
 """(** The chunks of a union whose field [i] is blocked: the chunks with the field at the final
    bytes of its reborrow. *)
Lemma prfn_uchunks_ghost {UL 𝔄l} i rc (x₀: ~~(𝔄l !!ₗ i)) ζi π :
  syn_sized (𝔄l !!ₗ i) → length rc ≤ length (union_chs UL 𝔄l) →
  prfn_uchunks (UL:=UL) rc
    (pinj (F:=λ 𝔅, (place_rfn 𝔅 + prfn_struct 𝔅)%type) i (inl (PlaceGhost x₀ ζi))) π =
  union_merge UL 𝔄l rc i (bfit (𝔄l !!ₗ i) ((π (uniq_prvar x₀ ζi)).2.1)).
Proof.
  intros Hs Hl. rewrite /prfn_uchunks psum_at_off_pinj prfn_bmask_inl /=.
  change (nth i (union_offs UL 𝔄l) 0%nat) with (union_off UL 𝔄l i).
  rewrite uover_some // union_merge_unfold /bfit decide_True_pi //.
  rewrite (syn_vbsize_sized x₀ Hs) fit_fit. done.
Qed.

Lemma chunks_map_ext chs rc F G :""", 1),
])
