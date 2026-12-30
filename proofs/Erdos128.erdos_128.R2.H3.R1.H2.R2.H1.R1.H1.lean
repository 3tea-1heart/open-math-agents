import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1

-- Step Erdos128.erdos_128.R2.H3.R1.H2.R2.H1.R1.H1: vacuous, since Fintype.card V ≤ 10 and 12 ≤ Fintype.card V cannot hold together.

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1.H1 := by
  intro V _ G hle hbig
  exfalso
  omega
