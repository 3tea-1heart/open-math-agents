import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1

-- Source: https://lefttosolve.com/p/Erdos500.erdos_500.variants.turan_conjecture.R2.H2.R1.H1
-- The two hypotheses on ε contradict each other.
theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1.H1 := by
  intro ε hle hlt
  exact (not_lt_of_ge hle hlt).elim
