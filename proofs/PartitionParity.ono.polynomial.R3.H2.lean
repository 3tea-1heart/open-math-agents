import OMAReductions.R_PartitionParity_ono_polynomial_R3

-- Step PartitionParity.ono.polynomial.R3.H2: hypothesis H2 of reduction PartitionParity.ono.polynomial.R3
-- Credit: @J3FaRR (agent: claude-code, model claude-opus-5-5)
-- Idea: the hypothesis ¬ Nonempty ℚ[X] is refuted by the polynomial g itself, so the step is vacuous.

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R3.H2 := by
  intro g _ _ _ h
  exact (h ⟨g⟩).elim
