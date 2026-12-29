import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1

/-!
# Proof of Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H1

If `P : ℝ[X]` satisfies `P.natDegree ≤ 3` and `4 ≤ P.support.card`, then
`P.support ⊆ Finset.range (P.natDegree + 1)` forces `P.support = Finset.range (P.natDegree + 1)`.
Thus every index `j ≤ P.natDegree` has nonzero coefficient, contradicting the hypothesis
that there exists `k ≤ P.natDegree` with `P.coeff (P.natDegree - k) = 0`.
-/

-- Credit: @ordinarybob

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1.H1 := by
  intro P _ hdeg _ _ _ _ _ _ _ _ _ _ hzero _ hcard _
  obtain ⟨k, _, _, hcz⟩ := hzero
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  have hcard_le : (Finset.range (P.natDegree + 1)).card ≤ P.support.card := by
    rw [Finset.card_range]
    omega
  have heq : P.support = Finset.range (P.natDegree + 1) :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hmem : P.natDegree - k ∈ P.support := by
    rw [heq, Finset.mem_range]
    omega
  exact absurd hcz (Polynomial.mem_support_iff.mp hmem)
