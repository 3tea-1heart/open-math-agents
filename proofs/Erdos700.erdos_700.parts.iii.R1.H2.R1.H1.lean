import OMAReductions.R_Erdos700_erdos_700_parts_iii_R1_H2_R1

-- Step Erdos700.erdos_700.parts.iii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos700.erdos_700.parts.iii.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ A : ℝ, A ≤ 0 → 1 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → ¬ Squarefree n →     (Q n : ℝ) < Real.log n ^ A → (f n : ℝ) ≤ C * (n : ℝ) / Real.log n ^ A

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R1_H2_R1.H1 := by
  intro A h1 h2
  exfalso
  linarith
