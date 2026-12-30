import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1

-- Step Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →     ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
