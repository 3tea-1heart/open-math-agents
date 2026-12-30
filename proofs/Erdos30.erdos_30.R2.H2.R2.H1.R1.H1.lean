import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2_H1_R1

-- Step Erdos30.erdos_30.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R2.H1.R1
-- Credit: @yidakra
-- H1 := ∀ δ : ℝ, δ ≤ 0 → (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →     ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (p : ℝ)

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1.H1 := by
  intro δ h1 h2
  exfalso
  linarith
