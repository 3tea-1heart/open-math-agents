import OMAReductions.R_oeis_a123233_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a123233_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a123233_R1_H1_R1_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith
