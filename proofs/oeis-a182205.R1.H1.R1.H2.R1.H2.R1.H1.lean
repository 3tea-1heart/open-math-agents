import OMAReductions.R_oeis_a182205_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a182205_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x
  unfold OMA.S_oeis_a182205.g
  split_ifs <;> omega
