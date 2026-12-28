import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2.R1.H1.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hp : Nat.Prime 909091 := by norm_num
  have hdvd : (909091 : ℕ) ∣ 10000001 * (10000001 - 1) := ⟨110000000, by norm_num⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 909091 hp hdvd
    omega
  · have := h 909091 hp hdvd
    omega
