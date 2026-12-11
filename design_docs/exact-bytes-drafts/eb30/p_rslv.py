import re, sys
base='~/verus-belt-exactbytes/src/lambda_verus/typing/'
p=base+'place_res_rslv.v'
s=open(p).read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt, (s.count(old), old[:90])
    s=s.replace(old,new)

# ---- uniq_res_cpd: the observation is the denotation of the referent ----
rep("""      ctask (advance_credits D) 1
        (⟨π, ∃ t, prfn_bpins_t (lty_rfn lt x0 ζm q) t π ∧
            (π (uniq_prvar x0 ξi)).1 = prfn_den_bt (lty_rfn lt x0 ζm q) t π⟩ ∗ G ∗""",
"""      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar x0 ξi)).1 = prfn_den (lty_rfn lt x0 ζm q) π⟩ ∗ G ∗""")
rep("""      (λ uπ, (∃ tπ, (∀ π, prfn_bpins_t r' (tπ π) π ∧ (uπ π).1 = prfn_den_b r' tπ π) ∧ tπ ./ ζl) ∧""",
"""      (λ uπ, (∃ tπ, (∀ π, prfn_bexact r' (tπ π) π ∧ (uπ π).1 = prfn_den_b r' tπ π) ∧ tπ ./ ζl) ∧""")
rep("""      { iPureIntro. split; [exists tπ0; split; [intros π; split; [apply (proj2 Hbd)|done]|]|].""",
"""      { iPureIntro. split; [exists tπ0; split;
          [intros π; split; [apply (proj2 (proj2 Hbd))|done]|]|].""")
rep("""    iModIntro. iFrame "G". iSplitR.
    { destruct Hu1 as (tπ1 & Hu1 & _).
      iApply (proph_obs_impl with "Obs")=> π /= Heq. exists (tπ1 π).
      split; [apply Hu1|]. by rewrite (uniq_prvar_app_irrel x0 x₀) Heq (proj2 (Hu1 π)). }""",
"""    iModIntro. iFrame "G". iSplitR.
    { destruct Hu1 as (tπ1 & Hu1 & _).
      iApply (proph_obs_impl with "Obs")=> π /= Heq.
      rewrite (uniq_prvar_app_irrel x0 x₀) Heq (proj2 (Hu1 π)) /prfn_den_b.
      apply (prfn_den_bt_exact r' (tπ1 π) π (proj1 (Hu1 π))). }""")

# ---- uniq_nval_res_cpd ----
rep("""      ctask (advance_credits D) 1
        (⟨π, ∃ t, prfn_bpins_t (lty_rfn lt (uniq_bor_current x) ζm q) t π ∧
          (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
            prfn_den_bt (lty_rfn lt (uniq_bor_current x) ζm q) t π⟩ ∗ G ∗""",
"""      ctask (advance_credits D) 1
        (⟨π, (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
          prfn_den (lty_rfn lt (uniq_bor_current x) ζm q) π⟩ ∗ G ∗""")
rep("""    iNext. iDestruct "N" as "[$ N]". iFrame "N". iIntros (Hbf).
    iApply (proph_obs_impl with "Obs")=> π [t [_ Heq]].
    by rewrite (uniq_prvar_app_irrel _ x0) Heq prfn_den_bt_bfree.""",
"""    iNext. iDestruct "N" as "[$ N]". iFrame "N". iIntros (Hbf).
    iApply (proph_obs_impl with "Obs")=> π Heq.
    by rewrite (uniq_prvar_app_irrel _ x0) Heq.""")

# ---- lty_res_uniq_cpd ----
rep("""  Lemma lty_res_uniq_cpd_b {𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true →
    lty_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm q π,
      ∃ t, prfn_bpins_t (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) t π ∧
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den_bt (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) t π).""",
"""  Lemma lty_res_uniq_cpd {𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true →
    lty_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm q π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) π).""")
rep("""  (** Without an unfolded union, the denotation does not depend on the bytes. *)
  Lemma lty_res_uniq_cpd {𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true → lty_bfree lt →
    lty_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm q π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm (false :: q)) π).
  Proof.
    intros Alv Alvs Hc Hn Hnu. eapply lty_res_impl; [by apply lty_res_uniq_cpd_b|].
    intros x ζm q π (t & _ & ->). apply prfn_den_bt_bfree, lty_rfn_bfree, Hnu.
  Qed.

""","")

# ---- vroot_res_uniq_cpd ----
rep("""  Lemma vroot_res_uniq_cpd_b {𝔄} `{!Sized 𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true →
    vroot_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm π,
      ∃ t, prfn_bpins_t (lty_rfn lt (uniq_bor_current x) ζm []) t π ∧
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den_bt (lty_rfn lt (uniq_bor_current x) ζm []) t π).""",
"""  Lemma vroot_res_uniq_cpd {𝔄} `{!Sized 𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true →
    vroot_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm []) π).""")
rep("""  Lemma vroot_res_uniq_cpd {𝔄} `{!Sized 𝔄} E L κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_is_cpd lt →
    lty_nblkin lt = true → lty_bfree lt →
    vroot_res E L (UniqLty lt κ) (ResUniqLty lt κ) 1 (λ x ζm π,
      (π (uniq_prvar (uniq_bor_current x) (uniq_bor_ξi x))).1 =
        prfn_den (lty_rfn lt (uniq_bor_current x) ζm []) π).
  Proof.
    intros Alv Alvs Hc Hn Hnu. eapply vroot_res_impl; [by apply vroot_res_uniq_cpd_b|].
    intros x ζm π (t & _ & ->). apply prfn_den_bt_bfree, lty_rfn_bfree, Hnu.
  Qed.

""","")

# ---- giveup_vplace_uniq_ctask ----
rep("""    ctask (advance_credits D) 1
      (⟨π, ∃ t, prfn_bpins_t (lty_rfn lt (uniq_bor_current x.1) x.2 []) t π ∧
        uniq_bor_future x.1 π = prfn_den_bt (lty_rfn lt (uniq_bor_current x.1) x.2 []) t π⟩ ∗
       llctx_interp L).""",
"""    ctask (advance_credits D) 1
      (⟨π, uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π⟩ ∗
       llctx_interp L).""")
rep("""    iAssert (ctask (advance_credits D) 1
      (⟨π, ∃ t, prfn_bpins_t (lty_rfn lt x0 ζm []) t π ∧
        (π (uniq_prvar x0 ξi)).1 = prfn_den_bt (lty_rfn lt x0 ζm []) t π⟩ ∗
        fractional.half γ))%I with "[N H1]" as "T".""",
"""    iAssert (ctask (advance_credits D) 1
      (⟨π, (π (uniq_prvar x0 ξi)).1 = prfn_den (lty_rfn lt x0 ζm []) π⟩ ∗
        fractional.half γ))%I with "[N H1]" as "T".""")
rep("""          iApply (proph_obs_impl with "Obs'")=> π /= ->. exists (bt_leaf []).
          split; [apply prfn_bpins_t_in|by rewrite /= prfn_den_bt_inl].""",
"""          iApply (proph_obs_impl with "Obs'")=> π /= ->. by rewrite /= prfn_den_inl.""")
rep("""          iApply (proph_obs_impl with "Obs'")=> π /= ->. exists (bt_leaf []). done.""",
"""          iApply (proph_obs_impl with "Obs'")=> π /= ->. done.""")
rep("""    iModIntro. iFrame "L". iApply (proph_obs_impl with "Obs'")=>/= π [t [Hpin Heq]].
    exists t. split; [done|]. rewrite uniq_bor_future_eq. exact Heq.""",
"""    iModIntro. iFrame "L". iApply (proph_obs_impl with "Obs'")=>/= π Heq.
    rewrite uniq_bor_future_eq. exact Heq.""")

# ---- type_giveup_vplace_uniq_instr ----
rep("""  Lemma type_giveup_vplace_uniq_b_instr {𝔄} E L I p κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_nblkref lt = true →
    typed_instr E L I +[p ◁ₗ UniqLty lt κ] (Skip;; #☠)%E (λ _, +[])
      (λ post '-[x], λ mask π, ∀ t,
        prfn_bpins_t (lty_rfn lt (uniq_bor_current x.1) x.2 []) t π →
        uniq_bor_future x.1 π = prfn_den_bt (lty_rfn lt (uniq_bor_current x.1) x.2 []) t π →
        post -[] mask π).""",
"""  Lemma type_giveup_vplace_uniq_instr {𝔄} E L I p κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_nblkref lt = true →
    typed_instr E L I +[p ◁ₗ UniqLty lt κ] (Skip;; #☠)%E (λ _, +[])
      (λ post '-[x], λ mask π,
        uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π →
        post -[] mask π).""")
rep("""    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= π [Imp [t [Hpin Heq]]].
    exact (Imp t Hpin Heq).""",
"""    iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=>/= π [Imp Heq].
    exact (Imp Heq).""")

# ---- ghost_giveup_vplace_uniq (was _beq) ----
rep("""  (** The give-up as a ghost change, paid with a package [⧗(S (S D))] at the depth [D] of the
      place, up to the bytes of the boxes ([≈ᵦ], without an unfolded union). *)
  Lemma ghost_giveup_vplace_uniq_beq {𝔄} E L κ (lt: lty 𝔄) x D tid v :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_nblkref lt = true →
    lty_nounion lt →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ ⧗(S (S D)) -∗ vplace_at (UniqLty lt κ) x D tid v ={⊤}=∗
    llctx_interp L ∗
    ⟨π, uniq_bor_future x.1 π ≈ᵦ prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π⟩.
  Proof.
    intros Alv Alvs Hnb Hnu.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iDestruct (giveup_vplace_uniq_ctask with "LFT LCNT TIME PROPH UNIQ E L P") as "T"; [done..|].
    iMod (pkg_credits with "TIME ⧗ ⧖") as "[£ _]"; [solve_ndisj|].
    rewrite /ctask. iMod "T". iMod ("T" with "£") as "[Obs $]". iModIntro.
    iApply (proph_obs_impl with "Obs")=> π [t [_ Heq]]. rewrite Heq.
    by apply prfn_den_bt_beq, lty_rfn_nounion.
  Qed.""",
"""  (** The give-up as a ghost change, paid with a package [⧗(S (S D))] at the depth [D] of the
      place. *)
  Lemma ghost_giveup_vplace_uniq {𝔄} E L κ (lt: lty 𝔄) x D tid v :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_nblkref lt = true →
    llft_ctx -∗ lcnt_ctx -∗ time_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗
    llctx_interp L -∗ ⧗(S (S D)) -∗ vplace_at (UniqLty lt κ) x D tid v ={⊤}=∗
    llctx_interp L ∗
    ⟨π, uniq_bor_future x.1 π = prfn_den (lty_rfn lt (uniq_bor_current x.1) x.2 []) π⟩.
  Proof.
    intros Alv Alvs Hnb.
    iIntros "#LFT #LCNT #TIME #PROPH #UNIQ #E L ⧗ P".
    iAssert (⧖D)%I as "#⧖". { by iDestruct "P" as "(_ & $ & _)". }
    iDestruct (giveup_vplace_uniq_ctask with "LFT LCNT TIME PROPH UNIQ E L P") as "T"; [done..|].
    iMod (pkg_credits with "TIME ⧗ ⧖") as "[£ _]"; [solve_ndisj|].
    rewrite /ctask. iMod "T". iMod ("T" with "£") as "[$ $]". done.
  Qed.""")
open(p,'w').write(s)
print("place_res_rslv.v patched")

# ---- delete the derived = / beq instr forms ----
i=s.index("""  (** Without an unfolded union, the denotation does not depend on the bytes. *)
  Lemma type_giveup_vplace_uniq_instr {𝔄} E L I p κ (lt: lty 𝔄) :
    lctx_lft_alive E L κ → lctx_lft_alive E L (lty_sbl lt) → lty_nblkref lt = true →
    lty_bfree lt →""")
j=s.index("End typing.")
s=s[:i]+s[j:]
open(p,'w').write(s)
print("derived giveup forms deleted")
