import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1_H2_R1

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H2.R1.H2.R1.H1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1_H2_R1.H1
  intro V hV hdec G hG hsmall hconn hlarge
  omega
