import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2_H2_R1

-- Case H1 of https://lefttosolve.com/r/153988
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro S h2 hs
  have h : 3 < (2 : ℕ) := (hs 2 h2).2.1
  exact ((by decide : ¬ 3 < (2 : ℕ)) h).elim
