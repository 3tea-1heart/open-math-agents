import OMAReductions.R_erdos_201_R1_H1_R1

-- Step erdos-201.R1.H1.R1.H1: hypothesis H1 of reduction erdos-201.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ η : ℝ, 0 < η →

theorem OMA.solution : OMA.R_erdos_201_R1_H1_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
