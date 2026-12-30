import OMAReductions.R_oeis_a081545_R1

-- Step oeis-a081545.R1.H1: hypothesis H1 of reduction oeis-a081545.R1
-- Credit: @qwe75983 with OpenAI Codex

/-! Compare the sorted members of the finite set with the initial segment of composites.
The comparison only needs the predicate on the chosen members, even for an empty set. -/

open OMA.S_oeis_a081545

theorem OMA.solution : OMA.R_oeis_a081545_R1.H1 := by
  intro k S hS hc
  have lower (i : ℕ) (hi : i < k) :
      Nat.nth IsComposite i ≤ S.orderEmbOfFin hS ⟨i, hi⟩ := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [Nat.nth_eq_sInf]
      refine Nat.sInf_le ⟨hc _ (S.orderEmbOfFin_mem hS _), ?_⟩
      intro j hj
      exact (ih j hj (hj.trans hi)).trans_lt
        ((S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr hj))
  calc
    compProd k = ∏ i : Fin k, Nat.nth IsComposite i.val :=
      (Fin.prod_univ_eq_prod_range (Nat.nth IsComposite) k).symm
    _ ≤ ∏ i : Fin k, S.orderEmbOfFin hS i :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => lower i.val i.isLt)
    _ = ∏ x ∈ S, x := by
      conv_rhs => rw [← S.image_orderEmbOfFin_univ hS, Finset.prod_image
        (S.orderEmbOfFin hS).injective.injOn]
