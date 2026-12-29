import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1: vacuous, since Fintype.card V ≤ 10 and 258 ≤ Fintype.card V cannot hold together.

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro V G _ _ hle _ _ _ _ _ _ _ _ _ _ _ _ _ hbig
  exfalso
  omega
