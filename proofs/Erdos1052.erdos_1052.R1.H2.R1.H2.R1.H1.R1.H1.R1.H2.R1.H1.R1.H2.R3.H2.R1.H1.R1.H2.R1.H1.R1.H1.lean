import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1.H1: vacuous window: z <= 300 contradicts the lower bound 25000 on (a multiple of) z.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z a h0
  intros
  exfalso
  have hb : (300 : ℕ) < 25000 := by decide +kernel
  omega
