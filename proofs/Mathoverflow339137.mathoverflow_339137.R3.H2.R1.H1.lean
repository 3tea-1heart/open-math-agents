import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1

theorem OMA.solution :
    OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1.H1 := by
  intro P Q hdeg _ _ _ _ _ _ _ _ _ _ hP_zero _ hcard _
  exfalso
  obtain ⟨k, hk_le, _, hk_zero⟩ := hP_zero
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := by
    intro m hm
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp m hm)
  have hcard_le : P.support.card ≤ (Finset.range (P.natDegree + 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_range] at hcard_le
  have hcard_eq : P.support.card = (Finset.range (P.natDegree + 1)).card := by
    rw [Finset.card_range]; omega
  have hsupp_eq : P.support = Finset.range (P.natDegree + 1) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hmem : P.natDegree - k ∈ P.support := by
    rw [hsupp_eq, Finset.mem_range]
    omega
  exact (Polynomial.mem_support_iff.mp hmem) hk_zero
