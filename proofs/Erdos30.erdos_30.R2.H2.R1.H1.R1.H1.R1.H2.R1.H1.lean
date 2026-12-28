import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @yidakra
-- The hypotheses η ≤ 0 and 0 < η contradict each other, so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro η h1 h2
  exact absurd h2 (not_lt.2 h1)
