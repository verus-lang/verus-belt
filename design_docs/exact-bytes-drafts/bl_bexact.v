
(** * Exact byte trees

  [prfn_bexact r t π]: at every box node of [r] (in its region and in the pointees of its boxes
  and the referents of its nested unique borrows), the bytes of the kid of the tree are those
  of the pointee ([prfn_breg]); at every union node, the bytes of the field in the tree give
  the chunks of the union ([prfn_uchunks]). The tree of a place is exact
  ([ltype_bown_exact]), so its denotation at the tree is [prfn_den] ([prfn_den_bt_exact]). *)
Fixpoint prfn_bexact {𝔄} : prfn 𝔄 → btree → proph_asn → Prop :=
  match 𝔄 return prfn 𝔄 → btree → proph_asn → Prop with
  | uniq_borₛ 𝔅 => λ r t π, match r with
      | inl _ => True
      | inr (_, r', _) => prfn_bexact r' (bt_kid t) π
      end
  | boxₛ 𝔅 => λ r t π, match r with
      | inl _ => True
      | inr (_, bs, r') => bt_bytes (bt_kid t) = prfn_breg r' bs π ∧ prfn_bexact r' (bt_kid t) π
      end
  | enumₛ EL 𝔅l => λ r t π, match r with
      | inl _ => True
      | inr s => psum_all_off (λ X o r', prfn_bexact (𝔄:=X) r' (tslice o X t) π) (enum_offs EL 𝔅l) s
      end
  | unionₛ UL 𝔅l => λ r t π, match r with
      | inl _ => True
      | inr s =>
          (let os := psum_osz syn_bsize (union_offs UL 𝔅l) s.2 in
           union_merge_at (union_chs UL 𝔅l) s.1 os.1 (list_slice os.1 os.2 (bt_bytes t))) =
            prfn_uchunks (UL:=UL) s.1 s.2 π ∧
          psum_all_off (λ X o r', prfn_bexact (𝔄:=X) r' (tslice o X t) π) (union_offs UL 𝔅l) s.2
      end
  | gstructₛ L u 𝔅l => λ r t π, match r with
      | inl _ => True
      | inr rs => pall_off (λ X o r', prfn_bexact (𝔄:=X) r' (fslice_t u o r' t) π)
          (struct_goffs L u 𝔅l) rs
      end
  | sliceₛ 𝔅 => λ r t π, match r with
      | inl _ => True
      | inr es => ∀ j e, es !! j = Some e → prfn_bexact e (tslice (j * syn_bsize 𝔅) 𝔅 t) π
      end
  | _ => λ _ _ _, True
  end.

Lemma prfn_den_bt_exact {𝔄} (r: prfn 𝔄) t π :
  prfn_bexact r t π → prfn_den_bt r t π = prfn_den r π.
Proof.
  move: 𝔄 r t. fix FIX 1. intros 𝔄 r t.
  destruct 𝔄; destruct r as [lr|rr]; try (clear FIX; by intros; rewrite /= ?prfn_den_inl);
    simpl; try (clear FIX; done).
  - destruct rr as [[l' r'] ξi]. simpl. intros H. f_equal. by apply FIX.
  - intros H. revert H. generalize (struct_goffs s b l) as offs. revert rr.
    induction l as [|𝔅 𝔅l IH]; intros rr offs; [by destruct rr|].
    destruct rr as [r rs]. simpl. intros [H1 H2]. f_equal; [by apply FIX|by apply IH].
  - intros H. revert H. generalize (enum_offs e l) as offs. revert rr.
    induction l as [|𝔅 𝔅l IH]; intros rr offs; [by destruct rr|].
    destruct rr as [r|rs]; simpl; intros H; f_equal; [by apply FIX|by apply IH].
  - intros H. change (list (prfn 𝔄)) in rr. rewrite -list_fmap_imap. apply imap_ext=> j r Hj.
    by apply FIX, (H j).
  - destruct rr as [rc s]. simpl. intros [Hc H]. f_equal; [exact Hc|].
    revert H. generalize (union_offs u l) as offs. clear Hc. revert s.
    induction l as [|𝔅 𝔅l IH]; intros s offs; [by destruct s|].
    destruct s as [r|s]; simpl; intros H; f_equal; [f_equal; by apply FIX|by apply IH].
  - destruct rr as [[l' bs] r']. simpl. intros [Hb H]. rewrite Hb. f_equal. by apply FIX.
Qed.
