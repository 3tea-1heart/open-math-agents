import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H2_R2

-- Credit: @SultanovIlnur
-- Step Erdos1137.erdos_1137.R1.H2.R1.H2.R1.H1.R1.H2.R2.H1: vacuous. The hypotheses bound one variable inconsistently.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro K b0 _ a b1
  have key : ∀ K : ℕ, K ≤ 303 → (K % 4 = 0) → (Odd K) → False := by decide +kernel
  exact (key K a b0 b1).elim
