import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H1_R1

-- Step Erdos64.erdos_64.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1: vacuous, since Fintype.card W ≤ 10 and 18 ≤ Fintype.card W cannot hold together.

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro W H _ _ hle _ _ _ _ _ _ _ _ _ hbig
  exfalso
  omega
