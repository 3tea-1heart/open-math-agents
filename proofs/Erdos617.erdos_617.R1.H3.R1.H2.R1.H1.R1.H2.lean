import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos617.erdos_617.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos617.erdos_617.R1.H3.R1.H2.R1.H1.R1
-- Credit: @derek1403
-- The hypotheses 300 < r and r <= 10 cannot hold together, so the statement holds vacuously.

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R1_H1_R1.H2
  intro r h300 _ h10
  omega
