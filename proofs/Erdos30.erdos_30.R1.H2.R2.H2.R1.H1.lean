import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H2_R1

-- Step Erdos30.erdos_30.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R1.H2.R2.H2.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R1.H1 := by
  intro ε hle hpos
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
