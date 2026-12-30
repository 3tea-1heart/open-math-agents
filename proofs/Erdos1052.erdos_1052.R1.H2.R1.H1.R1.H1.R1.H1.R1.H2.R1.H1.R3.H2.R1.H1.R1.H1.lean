import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca0160287702c7e77de94cfe2b9d992403aa9fa2/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1.R1.lean
-- Source: https://www.erdosproblems.com/1052
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro a ha P hprime hbig
  have hbound : (300 : ℕ) < 2 ^ 80 := by decide
  omega
