base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
def patch(f, subs):
    p=base+f
    s=open(p).read()
    for old,new,cnt in subs:
        assert s.count(old)==cnt, (f, s.count(old), old[:90])
        s=s.replace(old,new)
    open(p,'w').write(s)
    print("patched", f)

# cpd_unfold_uniq_gen: the exactness at the tree of the payload, not at any tree
patch('ltype.v', [
("""    (∃ rs, r = inr rs) → prfn_rsv r [] → (∀ t π, prfn_bpins_t r t π) →
    (∀ t π, prfn_bexact r t π) →
    prfn_pmeta r = syn_pmeta x → pm_valid (syn_pmeta x) →
    (∀ x' fbs, Q x' fbs → (∀ π, prfn_den_bt r (T x' fbs) π = vπ x' π) ∧""",
 """    (∃ rs, r = inr rs) → prfn_rsv r [] → (∀ t π, prfn_bpins_t r t π) →
    (∀ x' fbs, Q x' fbs → ∀ π, prfn_bexact r (T x' fbs) π) →
    prfn_pmeta r = syn_pmeta x → pm_valid (syn_pmeta x) →
    (∀ x' fbs, Q x' fbs → (∀ π, prfn_den_bt r (T x' fbs) π = vπ x' π) ∧""", 1),
("""    iDestruct (cpd_state_const with "Gh") as "Gh"; [intros π; apply Hbe|].""",
 """    iDestruct (cpd_state_const with "Gh") as "Gh"; [intros π; by apply (Hbe _ _ Hx'')|].""", 1),
("""      iSplit; [iPureIntro; eapply prfn_bok_const;
        [done|intros π; apply Hbp|intros π; apply Hbe]|].""",
 """      iSplit; [iPureIntro; eapply prfn_bok_const;
        [done|intros π; apply Hbp|intros π; by apply (Hbe _ _ Hx'')]|].""", 1),
# cpd_unfold_uniq: keep the "any tree" form and adapt the instantiation
("""    intros Hc Hu Hp Hrs Hr Hbp Hbe Hden Hpm Hpv Hconv.
    apply (cpd_unfold_uniq_gen lt κ ξi x (λ x' _, x = x') (λ _ fbs, bt_leaf fbs)); [done..| |
      by iIntros (???) "P"; iExists x; iFrame|].""",
 """    intros Hc Hu Hp Hrs Hr Hbp Hbe Hden Hpm Hpv Hconv.
    apply (cpd_unfold_uniq_gen lt κ ξi x (λ x' _, x = x') (λ _ fbs, bt_leaf fbs));
      [done|done|done|done|done|done|intros ?? _ π; apply Hbe|done|done| |
       by iIntros (???) "P"; iExists x; iFrame|done|done].""", 1),
])

# place_proj_cases.v: the box node is exact at the tree of the payload
patch('place_proj_cases.v', [
("""      [done|done|done|by eexists|apply prfn_rsv_in|intros; simpl; apply prfn_bpins_t_in|done|done| | | | |].
    + intros x' fbs [-> Hne]. split_and!; [|done|done]. intros π.
      by rewrite /= bt_kid_ptr // prfn_den_bt_inl.""",
 """      [done|done|done|by eexists|apply prfn_rsv_in|intros; simpl; apply prfn_bpins_t_in|
       intros x' fbs [-> Hne] π; by rewrite /= bt_kid_ptr|done|done| | | | |].
    + intros x' fbs [-> Hne]. split_and!; [|done|done]. intros π.
      by rewrite /= bt_kid_ptr // prfn_den_bt_inl.""", 1),
])
